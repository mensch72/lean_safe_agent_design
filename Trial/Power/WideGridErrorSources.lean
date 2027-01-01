import Trial.Power.WideOwnError

/-!
# Separating grid error from rule-change error at zero softness

At `β = 0` the soft rule is independent of its scores.  The constant zero-score soft rule therefore
follows the robot's own rule on both the continuum and a grid.  For this behaviour the fixed-model
grid estimates apply directly; in particular, the individual and aggregate power bounds do not need
the action and duration terms occurring in the general own-rule gap.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace WideOpen

namespace ErrorSources

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype A] {m : MetricPar} {r : SimpleFunc Y Y} {near : S → S → Prop}
  {ω a s v b t e : ℝ} {Vbar : H → S → ℝ} {VLbar : S → ℝ} {x' x : S}

/-- The soft rule with zero sharpness and zero scores, used as a canonical uniform behaviour. -/
noncomputable def zeroSoftRule (Ar : Type) [Fintype Ar] : Ar → ℝ :=
  softRule Finset.univ 0 (fun _ => 0)

/-- The constant zero-score soft rule is a behaviour. -/
theorem zeroSoftRule_isBehaviour (S : Type) (Ar : Type) [Fintype Ar] [Nonempty Ar] :
    IsBehaviour (fun _ : S => zeroSoftRule Ar) := by
  constructor
  · intro x b
    exact softRule_nonneg _ _ _ b
  · intro x
    simpa [zeroSoftRule] using
      (softRule_sum (t := (Finset.univ : Finset Ar)) Finset.univ_nonempty 0 (fun _ => 0))

/-- At zero sharpness the constant zero-score soft rule follows the continuum own rule. -/
theorem follows_zeroSoftRule [Fintype H] [Nonempty Ar] (hβ : m.β = 0) :
    O.Follows m Vbar VLbar (fun _ => zeroSoftRule Ar) := by
  refine ⟨zeroSoftRule_isBehaviour S Ar, ?_⟩
  intro x hx b
  simp [WideModel.widePi, hβ, zeroSoftRule, softRule]

/-- At zero sharpness the constant zero-score soft rule follows the own rule on every grid. -/
theorem followsOn_zeroSoftRule [Fintype H] [MeasurableSingletonClass Y] [Nonempty Ar]
    (hβ : m.β = 0) :
    O.FollowsOn m r Vbar VLbar (fun _ => zeroSoftRule Ar) := by
  refine ⟨zeroSoftRule_isBehaviour S Ar, ?_⟩
  intro x hx b
  simp [Hierarchy.metricPi, Hierarchy.menuAt, Hierarchy.single, WideModel.onGrid, hβ,
    zeroSoftRule, softRule]

/-- At zero sharpness an arbitrary grid own-rule behaviour and an arbitrary continuum own-rule
behaviour give the same action probability at near nonterminal states.  Thus the rule-change error
source is exactly zero, not merely bounded by the general `follows_error` estimate. -/
theorem gridRule_eq_continuumRule_of_beta_zero [Fintype H] [MeasurableSingletonClass Y]
    {φ φ' : S → Ar → ℝ} (hβ : m.β = 0) (hφ : O.Follows m Vbar VLbar φ)
    (hφ' : O.FollowsOn m r Vbar VLbar φ') (hv : O.Varies r near ω a s v b t)
    (hn : near x' x) (hx : x ∉ O.terminal) (c : Ar) : φ' x' c = φ x c := by
  have hx' : x' ∉ O.terminal := fun h' => hx ((hv.end_iff hn).1 h')
  rw [hφ'.2 x' hx' c, hφ.2 x hx c]
  simp [Hierarchy.metricPi, Hierarchy.menuAt, Hierarchy.single, WideModel.onGrid,
    WideModel.widePi, hβ, softRule]

/-- Variation for an open model restricts to variation for any constant behaviour.  This is the
formal step that removes the rule-change error source when the behaviour is fixed. -/
theorem varies_under_const (φ : S → Ar → ℝ) (hφ : IsBehaviour φ)
    (hconst : ∀ x y, φ x = φ y) (hv : O.Varies r near ω a s v b t) :
    (O.under φ).Varies r near ω a s v b t := by
  refine
    { land_nonneg := hv.land_nonneg
      start_nonneg := hv.start_nonneg
      vol_nonneg := hv.vol_nonneg
      act_nonneg := hv.act_nonneg
      dur_nonneg := hv.dur_nonneg
      refl := hv.refl
      step := hv.step
      rank_eq := hv.rank_eq
      end_iff := hv.end_iff
      land := ?_
      start := ?_
      vol := hv.vol
      act := ?_
      dur_land := hv.dur_land
      dur_start := hv.dur_start }
  · intro h o j x z z' hz
    change (∑ b, φ x b * O.aimIf h o j b x z) ≤
      2 ^ a * ∑ b, φ x b * O.aimIf h o j b x z'
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv.land h o j b x z z' hz) (hφ.nonneg x b)
  · intro x' x hn hx h o j y
    change Upto s (∑ b, φ x' b * O.aimIf h o j b x' y)
      (∑ b, φ x b * O.aimIf h o j b x y)
    rw [hconst x' x]
    exact upto_sum Finset.univ fun b _ =>
      (hv.start hn hx h o j b y).const_mul (hφ.nonneg x b)
  · intro x' x hn hx c y
    change Upto b (φ x' c * O.move c x' y) (φ x c * O.move c x y)
    rw [hconst x' x]
    exact (hv.act hn hx c y).const_mul (hφ.nonneg x c)

section FixedBounds

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
  [Fintype H] [Nonempty H] [Nonempty Ar]

/-- The fixed-behaviour individual-power grid bound for the canonical uniform own rule. -/
theorem gridI_zeroSoftRule_error (hO : O.Ok) (hv : O.Varies r near ω a s v b t)
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal →
      Upto (m.ζ * e) (Vbar h x') (Vbar h x)) (h : H) (hn : near x' x) :
    |(((O.under fun _ => zeroSoftRule Ar).gridHier r).metricI m
        (WideModel.gridBar Vbar) h (WideModel.gridAt x')) -
      (O.under fun _ => zeroSoftRule Ar).wideI m Vbar h x| ≤
        e + (O.rank x : ℝ) * (a + s + v / m.ζ) := by
  have hq : IsBehaviour (fun _ : S => zeroSoftRule Ar) := zeroSoftRule_isBehaviour S Ar
  have hW : (O.under fun _ => zeroSoftRule Ar).Ok :=
    hO.under_const (hq.nonneg x) (hq.sum_one x)
  have hvW : (O.under fun _ => zeroSoftRule Ar).Varies r near ω a s v b t :=
    varies_under_const (fun _ => zeroSoftRule Ar) hq (fun _ _ => rfl) hv
  exact WideModel.gridI_error hW hvW hζ hp hV h1 he hVb h hn

/-- The fixed-behaviour aggregate-power grid bound for the canonical uniform own rule. -/
theorem gridP_zeroSoftRule_error (hO : O.Ok) (hv : O.Varies r near ω a s v b t)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal →
      Upto (m.ζ * e) (Vbar h x') (Vbar h x)) (hn : near x' x) :
    |(((O.under fun _ => zeroSoftRule Ar).gridHier r).metricP m
        (WideModel.gridBar Vbar) (WideModel.gridAt x')) -
      (O.under fun _ => zeroSoftRule Ar).wideP m Vbar x| ≤
        e + (O.rank x : ℝ) * (a + s + v / m.ζ) := by
  have hq : IsBehaviour (fun _ : S => zeroSoftRule Ar) := zeroSoftRule_isBehaviour S Ar
  have hW : (O.under fun _ => zeroSoftRule Ar).Ok :=
    hO.under_const (hq.nonneg x) (hq.sum_one x)
  have hvW : (O.under fun _ => zeroSoftRule Ar).Varies r near ω a s v b t :=
    varies_under_const (fun _ => zeroSoftRule Ar) hq (fun _ _ => rfl) hv
  exact WideModel.gridP_error hW hvW hζ hξ hp hV h1 he hVb hn

/-- The fixed individual-power bound is strictly below the general own-rule gap at zero sharpness
when moves remain and action/duration variation is positive. -/
theorem fixedI_lt_gap_of_beta_zero (hβ : m.β = 0) (hη : 0 < m.η) {n : ℕ}
    (hn : 0 < n) (hextra : 0 < b + v + 2 * t) :
    e + (n : ℝ) * (a + s + v / m.ζ) < m.gap a s v b t e n := by
  rw [MetricPar.gap_of_beta hβ]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (b + v + 2 * t) / m.η := div_pos hextra hη
  nlinarith [mul_pos hn' hpos]

/-- For the canonical uniform own rule, the actual individual-power error is strictly below the
general `follows_I_error` gap in the nondegenerate zero-sharpness regime. -/
theorem gridI_zeroSoftRule_lt_gap (hO : O.Ok) (hv : O.Varies r near ω a s v b t)
    (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : m.β = 0) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal →
      Upto (m.ζ * e) (Vbar h x') (Vbar h x)) (h : H) (hn : near x' x)
    (hrank : 0 < O.rank x) (hextra : 0 < b + v + 2 * t) :
    |(((O.under fun _ => zeroSoftRule Ar).gridHier r).metricI m
        (WideModel.gridBar Vbar) h (WideModel.gridAt x')) -
      (O.under fun _ => zeroSoftRule Ar).wideI m Vbar h x| <
        m.gap a s v b t e (O.rank x) := by
  exact (gridI_zeroSoftRule_error hO hv hζ hp hV h1 he hVb h hn).trans_lt
    (fixedI_lt_gap_of_beta_zero hβ hη hrank hextra)

/-- For the canonical uniform own rule, the actual aggregate-power error is strictly below the
general `follows_P_error` gap in the nondegenerate zero-sharpness regime. -/
theorem gridP_zeroSoftRule_lt_gap (hO : O.Ok) (hv : O.Varies r near ω a s v b t)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : m.β = 0) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal →
      Upto (m.ζ * e) (Vbar h x') (Vbar h x)) (hn : near x' x)
    (hrank : 0 < O.rank x) (hextra : 0 < b + v + 2 * t) :
    |(((O.under fun _ => zeroSoftRule Ar).gridHier r).metricP m
        (WideModel.gridBar Vbar) (WideModel.gridAt x')) -
      (O.under fun _ => zeroSoftRule Ar).wideP m Vbar x| <
        m.gap a s v b t e (O.rank x) := by
  exact (gridP_zeroSoftRule_error hO hv hζ hξ hp hV h1 he hVb hn).trans_lt
    (fixedI_lt_gap_of_beta_zero hβ hη hrank hextra)

end FixedBounds

end ErrorSources

end WideOpen

end SafeAgents
