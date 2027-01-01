import Trial.Power.WideOwnError
import Trial.Power.WideMoveCongr

/-!
# The zero-softness grid bound without the long-term variation term

When `β = 0`, every own-rule behaviour is uniform at every nonterminal state.  The
fixed-behaviour grid estimate therefore applies after replacing both behaviours by one constant
uniform behaviour.  For individual and aggregate power this removes the action, volume and
duration variation needed only by the long-term estimate.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace WideOpen

namespace ZeroBetaGrid

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype A] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t e : ℝ} {x' x : S}
  {φ ψ : S → Ar → ℝ}

/-- Grid counts do not depend on choices at terminal states. -/
theorem gridV_congr_of_nonterminal [MeasurableSingletonClass Y]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hr : O.Keeps r)
    (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    (hagree : ∀ y, y ∉ O.terminal → φ y = ψ y) (z : S) (h : H) :
    (O.under φ).gridV m r Vbar h z = (O.under ψ).gridV m r Vbar h z := by
  have key : ∀ n, ∀ y : S, O.rank y = n → ∀ h : H,
      (O.under φ).gridV m r Vbar h y = (O.under ψ).gridV m r Vbar h y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hyr h
      subst hyr
      by_cases hy : y ∈ O.terminal
      · rw [WideModel.gridV_end (O.under φ) m r Vbar h hy,
          WideModel.gridV_end (O.under ψ) m r Vbar h hy]
      · rw [WideModel.gridV_move (hO φ hφ) hζ hp hr Vbar h hy,
          WideModel.gridV_move (hO ψ hψ) hζ hp hr Vbar h hy]
        apply congrArg (fun u : ℝ => 1 + u)
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        have hnow : φ y = ψ y := hagree y hy
        have hdens : (O.under φ).gridDens m r h y z = (O.under ψ).gridDens m r h y z := by
          simp only [WideModel.gridDens, WideModel.cellChance, WideOpen.under, hnow]
        rw [hdens]
        change (O.under ψ).gridDens m r h y z *
            (O.under φ).gridV m r Vbar h (O.next y (r z)) =
          (O.under ψ).gridDens m r h y z *
            (O.under ψ).gridV m r Vbar h (O.next y (r z))
        by_cases hz : O.rank (O.next y (r z)) < O.rank y
        · rw [ih (O.rank (O.next y (r z))) hz (O.next y (r z)) rfl h]
        · have hz' : O.rank y ≤ O.rank (O.next y (r z)) := Nat.le_of_not_gt hz
          rw [WideModel.gridDens_eq_zero (hO ψ hψ) hζ hr h hy hz', zero_mul, zero_mul]
  exact key (O.rank z) z rfl h

/-- Individual grid power does not depend on choices at terminal states. -/
theorem gridI_congr_of_nonterminal [MeasurableSingletonClass Y]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hr : O.Keeps r)
    (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    (hagree : ∀ y, y ∉ O.terminal → φ y = ψ y) (z : S) (h : H) :
    ((O.under φ).gridHier r).metricI m (WideModel.gridBar Vbar) h (WideModel.gridAt z) =
      ((O.under ψ).gridHier r).metricI m (WideModel.gridBar Vbar) h (WideModel.gridAt z) := by
  change levelI m.ζ ((O.under φ).gridV m r Vbar h z) =
    levelI m.ζ ((O.under ψ).gridV m r Vbar h z)
  rw [gridV_congr_of_nonterminal hO hζ hp hr hφ hψ hagree z h]

/-- Aggregate grid power does not depend on choices at terminal states. -/
theorem gridP_congr_of_nonterminal [Fintype H] [MeasurableSingletonClass Y]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hr : O.Keeps r)
    (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    (hagree : ∀ y, y ∉ O.terminal → φ y = ψ y) (z : S) :
    ((O.under φ).gridHier r).metricP m (WideModel.gridBar Vbar) (WideModel.gridAt z) =
      ((O.under ψ).gridHier r).metricP m (WideModel.gridBar Vbar) (WideModel.gridAt z) := by
  apply congrArg (fun I : H → ℝ => levelP m.ξ O.humans I)
  funext h
  exact gridI_congr_of_nonterminal hO hζ hp hr hφ hψ hagree z h

/-- Individual continuum power does not depend on choices at terminal states. -/
theorem wideI_congr_of_nonterminal [Fintype H]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    (hagree : ∀ y, y ∉ O.terminal → φ y = ψ y) (z : S) (h : H) :
    (O.under φ).wideI m Vbar h z = (O.under ψ).wideI m Vbar h z := by
  simp only [WideModel.wideI]
  rw [wideV_congr_later hO hζ hφ hψ z (fun y hy _ => hagree y hy)
    (fun hz => hagree z hz) h]

/-- Aggregate continuum power does not depend on choices at terminal states. -/
theorem wideP_congr_of_nonterminal [Fintype H]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hφ : IsBehaviour φ) (hψ : IsBehaviour ψ)
    (hagree : ∀ y, y ∉ O.terminal → φ y = ψ y) (z : S) :
    (O.under φ).wideP m Vbar z = (O.under ψ).wideP m Vbar z :=
  wideP_congr_later hO hζ hφ hψ z (fun y hy _ => hagree y hy) (fun hz => hagree z hz)

/-- The constant zero-score soft rule. -/
noncomputable def uniformLaw (Ar : Type) [Fintype Ar] : Ar → ℝ :=
  softRule Finset.univ 0 (fun _ => 0)

/-- The constant zero-score soft rule is a behaviour. -/
theorem uniformLaw_isBehaviour (S : Type) (Ar : Type) [Fintype Ar] [Nonempty Ar] :
    IsBehaviour (fun _ : S => uniformLaw Ar) := by
  constructor
  · intro x b
    exact softRule_nonneg _ _ _ b
  · intro x
    simpa [uniformLaw] using
      (softRule_sum (t := (Finset.univ : Finset Ar)) Finset.univ_nonempty 0 (fun _ => 0))

/-- At zero softness the soft rule is independent of all scores. -/
theorem softRule_zero_congr {Ar : Type} (t : Finset Ar) (Q Q' : Ar → ℝ) (b : Ar) :
    softRule t 0 Q b = softRule t 0 Q' b := by
  simp [softRule]

/-- A continuum own-rule behaviour is uniform wherever the model goes on when `β = 0`. -/
theorem follows_eq_uniformLaw [Fintype H] [Nonempty Ar] {m : MetricPar} (hβ : m.β = 0)
    (hφ : O.Follows m Vbar VLbar φ) {z : S} (hz : z ∉ O.terminal) :
    φ z = uniformLaw Ar := by
  funext b
  rw [hφ.2 z hz b]
  simp only [WideModel.widePi, hβ]
  exact softRule_zero_congr Finset.univ _ _ b

/-- A grid own-rule behaviour is uniform wherever the model goes on when `β = 0`. -/
theorem followsOn_eq_uniformLaw [Fintype H] [Nonempty Ar] [MeasurableSingletonClass Y]
    {m : MetricPar} (hβ : m.β = 0) (hφ : O.FollowsOn m r Vbar VLbar φ)
    {z : S} (hz : z ∉ O.terminal) : φ z = uniformLaw Ar := by
  funext b
  rw [hφ.2 z hz b]
  change softRule Finset.univ m.β _ b = uniformLaw Ar b
  rw [hβ]
  exact softRule_zero_congr Finset.univ _ _ b

/-- Variation for an open model gives variation for the model with a constant behaviour. -/
theorem varies_under_const {q : Ar → ℝ} (hq : ∀ c, 0 ≤ q c)
    (hv : O.Varies r near ω a s v b t) :
    (O.under fun _ => q).Varies r near ω a s v b t where
  land_nonneg := hv.land_nonneg
  start_nonneg := hv.start_nonneg
  vol_nonneg := hv.vol_nonneg
  act_nonneg := hv.act_nonneg
  dur_nonneg := hv.dur_nonneg
  refl := hv.refl
  step := hv.step
  rank_eq := hv.rank_eq
  end_iff := hv.end_iff
  land h o j z y y' hz := by
    show (∑ b, q b * O.aimIf h o j b z y) ≤
      2 ^ a * ∑ b, q b * O.aimIf h o j b z y'
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv.land h o j b z y y' hz) (hq b)
  start {x' x} hn hx h o j y := by
    change Upto s (∑ b, q b * O.aimIf h o j b x' y) (∑ b, q b * O.aimIf h o j b x y)
    exact upto_sum Finset.univ fun b _ => (hv.start hn hx h o j b y).const_mul (hq b)
  vol := hv.vol
  act {x' x} hn hx c y := by
    change Upto b (q c * O.move c x' y) (q c * O.move c x y)
    exact (hv.act hn hx c y).const_mul (hq c)
  dur_land := hv.dur_land
  dur_start := hv.dur_start

end ZeroBetaGrid

end WideOpen

end SafeAgents
