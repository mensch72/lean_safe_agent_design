import Trial.Power.WideOwnError

/-!
# Own-rule grid errors when the robot has only one action

With a nonempty subsingleton action type, normalization forces every robot behaviour to be
constant one.  The own-rule grid and continuum metrics therefore reduce to the fixed-behaviour
metrics.  In particular, their errors satisfy the linear fixed-grid bounds for every softness
`β`, rather than the general own-rule bound with feedback factor `pace m`.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace WideOpen.OneAction

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype A] {r : SimpleFunc Y Y} {near : S → S → Prop}
  {ω a s v b t : ℝ}

/-- Normalization forces a behaviour to be constant one when there is only one action. -/
theorem isBehaviour_eq_one [Subsingleton Ar] [Nonempty Ar] {φ : S → Ar → ℝ}
    (hφ : IsBehaviour φ) : φ = fun _ _ => (1 : ℝ) := by
  classical
  obtain ⟨c⟩ := (inferInstance : Nonempty Ar)
  funext x b
  have hbc : b = c := Subsingleton.elim _ _
  subst b
  have hsum := hφ.sum_one x
  rw [Fintype.sum_eq_single c (fun y hy => (hy (Subsingleton.elim y c)).elim)] at hsum
  simpa using hsum

/-- Two behaviours have zero probability error when there is only one robot action. -/
theorem follows_error_of_subsingleton [Subsingleton Ar] [Nonempty Ar]
    {φ φ' : S → Ar → ℝ} (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x' x : S) (c : Ar) :
    Upto 0 (φ' x' c) (φ x c) := by
  rw [isBehaviour_eq_one hφ, isBehaviour_eq_one hφ']
  norm_num [Upto]

/-- Variation for each robot action transports to the model with the constant-one behaviour. -/
theorem varies_under_one [Subsingleton Ar] [Nonempty Ar]
    (hv : O.Varies r near ω a s v b t) :
    (O.under fun _ _ => (1 : ℝ)).Varies r near ω a s v b t := by
  classical
  let c : Ar := Classical.arbitrary Ar
  have haim (h : H) (o : Option A) (j : J) (x : S) (y : Y) :
      (O.under fun _ _ => (1 : ℝ)).aim h o j x y = O.aimIf h o j c x y := by
    change (∑ b, (1 : ℝ) * O.aimIf h o j b x y) = O.aimIf h o j c x y
    rw [Fintype.sum_subsingleton _ c]
    simp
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
    rw [haim, haim]
    exact hv.land h o j c x z z' hz
  · intro x' x hn hx h o j y
    rw [haim, haim]
    exact hv.start hn hx h o j c y
  · intro x' x hn hx c' y
    simpa only [WideOpen.under, one_mul] using hv.act hn hx c' y

section Metrics

variable {m : MetricPar} {x' x : S} {φ φ' : S → Ar → ℝ}
  [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
  [Fintype H] [Nonempty H] [Nonempty Ar] [Subsingleton Ar]
  {Vbar : H → S → ℝ} {VLbar : S → ℝ} {e : ℝ}

/-- With one robot action, the own-rule individual-power error has the fixed-grid bound,
independently of `β`, robot-action variation and durations. -/
theorem follows_I_error_of_subsingleton (hO : O.Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ') (h : H)
    (hn : near x' x) :
    |((O.under φ').gridHier r).metricI m (WideModel.gridBar Vbar) h
      (WideModel.gridAt x') - (O.under φ).wideI m Vbar h x| ≤
        e + O.rank x * (a + s + v / m.ζ) := by
  rw [isBehaviour_eq_one hφ.1, isBehaviour_eq_one hφ'.1]
  have hW : (O.under fun _ _ => (1 : ℝ)).Ok :=
    hO.under_const (fun _ => zero_le_one) (by
      simpa using Fintype.sum_subsingleton (fun _ : Ar => (1 : ℝ)) (Classical.arbitrary Ar))
  exact WideModel.gridI_error hW (varies_under_one hv) hζ hp hV h1 he hVb h hn

end Metrics

end WideOpen.OneAction

end SafeAgents
