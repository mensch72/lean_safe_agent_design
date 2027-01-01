import Trial.Power.WideGridErrorSources
import Trial.Power.WideGridZeroBeta

/-!
# Own-rule grid errors when the action law is constant off terminal states

If the continuum and grid own-rule behaviours agree with one constant law wherever the model
goes on, there is no rule-change feedback.  The fixed-behaviour grid estimates therefore apply
for every softness `β`, including models with several robot actions.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace WideOpen

namespace ActionIndependentGrid

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype A] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t e : ℝ} {x' x : S}
  {φ φ' : S → Ar → ℝ} {q : Ar → ℝ}

/-- The sound model associated with a constant action law. -/
theorem ok_under_constant [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S]
    [TopologicalSpace Y] [CompactSpace Y] [OpensMeasurableSpace Y]
    (hO : O.Ok) (hq : IsBehaviour (fun _ : S => q)) (x : S) : (O.under fun _ => q).Ok :=
  hO.under_const (hq.nonneg x) (hq.sum_one x)

/-- Open-model variation restricts to a constant action law. -/
theorem varies_under_constant (hq : IsBehaviour (fun _ : S => q))
    (hv : O.Varies r near ω a s v b t) :
    (O.under fun _ => q).Varies r near ω a s v b t :=
  ErrorSources.varies_under_const (fun _ : S => q) hq (fun _ _ => rfl) hv

section Metrics

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
  [Fintype H] [Nonempty H] [Nonempty Ar]

/-- Long-term counts on a grid do not depend on choices at terminal states. -/
theorem gridVL_congr_of_nonterminal {ψ : S → Ar → ℝ} (hO : O.Fits) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : O.Keeps r) (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    (hagree : ∀ y, y ∉ O.terminal → φ y = ψ y) (z : S) :
    (O.under φ).gridVL m r Vbar VLbar z = (O.under ψ).gridVL m r Vbar VLbar z := by
  classical
  have key : ∀ n, ∀ y : S, O.rank y = n →
      (O.under φ).gridVL m r Vbar VLbar y = (O.under ψ).gridVL m r Vbar VLbar y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hyr
      subst hyr
      by_cases hy : y ∈ O.terminal
      · rw [WideModel.gridVL_end (O.under φ) m r Vbar VLbar hy,
          WideModel.gridVL_end (O.under ψ) m r Vbar VLbar hy]
      · rw [WideModel.gridVL_move (hO φ hφ) m hr Vbar VLbar hy,
          WideModel.gridVL_move (hO ψ hψ) m hr Vbar VLbar hy]
        have hnow : φ y = ψ y := hagree y hy
        have hP : ((O.under φ).gridHier r).metricP m (WideModel.gridBar Vbar)
            (WideModel.gridAt y) = ((O.under ψ).gridHier r).metricP m
            (WideModel.gridBar Vbar) (WideModel.gridAt y) :=
          ZeroBetaGrid.gridP_congr_of_nonterminal hO hζ hp hr hφ hψ hagree y
        have hlow : (O.under φ).gridLow m r Vbar y = (O.under ψ).gridLow m r Vbar y := by
          unfold WideModel.gridLow Hierarchy.metricLow
          rw [hP]
        have hrob : (O.under φ).robot y = (O.under ψ).robot y := hnow
        rw [hlow, hrob]
        apply Finset.sum_congr rfl
        intro c _
        apply congrArg (fun t : ℝ => (O.under ψ).robot y c * t)
        simp only [WideModel.gridStay]
        apply integral_congr_ae
        filter_upwards [] with z
        change O.move c y z * (stayExp m.ωr (O.dur c y (r z)) * (O.under ψ).gridLow m r Vbar y +
            expFactor m.ωr (O.dur c y (r z)) * (O.under φ).gridVL m r Vbar VLbar (O.next y (r z))) =
          O.move c y z * (stayExp m.ωr (O.dur c y (r z)) * (O.under ψ).gridLow m r Vbar y +
            expFactor m.ωr (O.dur c y (r z)) * (O.under ψ).gridVL m r Vbar VLbar (O.next y (r z)))
        by_cases hz : O.rank (O.next y (r z)) < O.rank y
        · rw [show (O.under φ).gridVL m r Vbar VLbar (O.next y (r z)) =
              (O.under ψ).gridVL m r Vbar VLbar (O.next y (r z)) from
            ih (O.rank (O.next y (r z))) hz (O.next y (r z)) rfl]
        · have hz' : O.rank y ≤ O.rank (O.next y (r z)) := Nat.le_of_not_gt hz
          have hzr : O.rank y ≤ O.rank (O.next y z) := by
            rw [← hr y z]
            exact hz'
          have hmoveφ : O.move c y z = 0 := (hO φ hφ).move_rank c y hy z hzr
          rw [hmoveφ]
          simp
  exact key (O.rank z) z rfl

/-- If both own-rule behaviours are the same constant law off terminal states, the
individual-power error has the fixed-grid bound, independently of `β`. -/
theorem follows_I_error_of_constant_on_nonterminal (hO : O.Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hq : IsBehaviour (fun _ : S => q)) (hφ : O.Follows m Vbar VLbar φ)
    (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hφq : ∀ y, y ∉ O.terminal → φ y = q) (hφ'q : ∀ y, y ∉ O.terminal → φ' y = q)
    (h : H) (hn : near x' x) :
    |((O.under φ').gridHier r).metricI m (WideModel.gridBar Vbar) h
      (WideModel.gridAt x') - (O.under φ).wideI m Vbar h x| ≤
        e + O.rank x * (a + s + v / m.ζ) := by
  have hW : (O.under fun _ => q).Ok := ok_under_constant hO hq x
  have hvW : (O.under fun _ => q).Varies r near m.ωr a s v b t :=
    varies_under_constant hq hv
  have hgrid : ((O.under φ').gridHier r).metricI m (WideModel.gridBar Vbar) h
      (WideModel.gridAt x') = ((O.under fun _ => q).gridHier r).metricI m
      (WideModel.gridBar Vbar) h (WideModel.gridAt x') :=
    ZeroBetaGrid.gridI_congr_of_nonterminal hO.fits hζ hp hv.keeps hφ'.1 hq
      (fun y hy => hφ'q y hy) x' h
  have hwide : (O.under φ).wideI m Vbar h x = (O.under fun _ => q).wideI m Vbar h x :=
    ZeroBetaGrid.wideI_congr_of_nonterminal hO.fits hζ hφ.1 hq
      (fun y hy => hφq y hy) x h
  rw [hgrid, hwide]
  exact WideModel.gridI_error hW hvW hζ hp hV h1 he hVb h hn

/-- If both own-rule behaviours are the same constant law off terminal states, the
aggregate-power error has the fixed-grid bound, independently of `β`. -/
theorem follows_P_error_of_constant_on_nonterminal (hO : O.Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hq : IsBehaviour (fun _ : S => q)) (hφ : O.Follows m Vbar VLbar φ)
    (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hφq : ∀ y, y ∉ O.terminal → φ y = q) (hφ'q : ∀ y, y ∉ O.terminal → φ' y = q)
    (hn : near x' x) :
    |((O.under φ').gridHier r).metricP m (WideModel.gridBar Vbar)
      (WideModel.gridAt x') - (O.under φ).wideP m Vbar x| ≤
        e + O.rank x * (a + s + v / m.ζ) := by
  have hW : (O.under fun _ => q).Ok := ok_under_constant hO hq x
  have hvW : (O.under fun _ => q).Varies r near m.ωr a s v b t :=
    varies_under_constant hq hv
  have hgrid : ((O.under φ').gridHier r).metricP m (WideModel.gridBar Vbar)
      (WideModel.gridAt x') = ((O.under fun _ => q).gridHier r).metricP m
      (WideModel.gridBar Vbar) (WideModel.gridAt x') :=
    ZeroBetaGrid.gridP_congr_of_nonterminal hO.fits hζ hp hv.keeps hφ'.1 hq
      (fun y hy => hφ'q y hy) x'
  have hwide : (O.under φ).wideP m Vbar x = (O.under fun _ => q).wideP m Vbar x :=
    ZeroBetaGrid.wideP_congr_of_nonterminal hO.fits hζ hφ.1 hq
      (fun y hy => hφq y hy) x
  rw [hgrid, hwide]
  exact WideModel.gridP_error hW hvW hζ hξ hp hV h1 he hVb hn

/-- Under the same constant-law hypothesis, the own-rule probability error is exactly zero
at near nonterminal states. -/
theorem follows_error_of_constant_on_nonterminal (hv : O.Varies r near ω a s v b t)
    (hφq : ∀ y, y ∉ O.terminal → φ y = q) (hφ'q : ∀ y, y ∉ O.terminal → φ' y = q)
    (hn : near x' x) (hx : x ∉ O.terminal) (c : Ar) :
    Upto 0 (φ' x' c) (φ x c) := by
  have hx' : x' ∉ O.terminal := fun h' => hx ((hv.end_iff hn).1 h')
  rw [hφ'q x' hx', hφq x hx]
  norm_num [Upto]

end Metrics

end ActionIndependentGrid

end WideOpen

end SafeAgents
