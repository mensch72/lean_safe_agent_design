import Trial.Power.WideMoveLandingIndependent
import Trial.Power.WideMoveLowReduction
import Trial.Power.WideMoveNonneg

/-!
# Existence for landing-independent transitions and arbitrary behaviours

Constant landing maps make every continuation occurring in a one-state update
constant in the integration variable.  The present-stay integral can therefore
be split using a constant reference behaviour, without measurability of the
actual behaviour.  The varying present lack is continuous by
`continuous_countAt_of_next_const`; the other two coefficients are constant.
-/

namespace SafeAgents.WideOpen.LandingIndependent

open MeasureTheory Constrained WideGrid Set Filter
open WideRule
open scoped Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- The part of a present-stay action mean multiplying the present lack. -/
noncomputable def stayCoeff (O : WideOpen H A Ar J S Y) (m : MetricPar)
    (x : S) (b : Ar) : ℝ :=
  ∫ z, O.move b x z * stayExp m.ωr (O.dur b x z) ∂O.vol x

/-- The part of a present-stay action mean coming from the old later values. -/
noncomputable def laterCoeff (O : WideOpen H A Ar J S Y) (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (p : S → Ar → ℝ) (x : S) (b : Ar) : ℝ :=
  ∫ z, O.move b x z * expFactor m.ωr (O.dur b x z) *
    (O.under p).wideVL m Vbar VLbar (O.next x z) ∂O.vol x

/-- A continuation read through a constant landing map is measurable and bounded,
even when the behaviour defining it is completely arbitrary. -/
theorem measurable_bounded_later_of_next_const {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} {p : S → Ar → ℝ} {x : S}
    (hnext : ∀ z z' : Y, O.next x z = O.next x z') :
    Measurable (fun z : Y => (O.under p).wideVL m Vbar VLbar (O.next x z)) ∧
      ∃ M : ℝ, ∀ z, |(O.under p).wideVL m Vbar VLbar (O.next x z)| ≤ M := by
  let w : Y → ℝ := fun z => (O.under p).wideVL m Vbar VLbar (O.next x z)
  have hw : Measurable w := measurable_const' fun z z' => by
    dsimp [w]
    rw [hnext z z']
  refine ⟨hw, ?_⟩
  cases isEmpty_or_nonempty Y with
  | inl hY =>
      letI := hY
      exact ⟨0, fun z => isEmptyElim z⟩
  | inr hY =>
      letI := hY
      let z₀ : Y := Classical.choice hY
      refine ⟨|w z₀|, fun z => ?_⟩
      have hz : w z = w z₀ := by
        dsimp [w]
        rw [hnext z z₀]
      change |w z| ≤ |w z₀|
      rw [hz]

/-- Under constant landings, a one-state update splits into the new present lack
times a fixed stay coefficient plus a fixed later coefficient.  No measurability
of `p` is needed. -/
theorem moveArg_update_eq_stayCoeff_add_laterCoeff [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) (hx : x ∉ O.terminal)
    (hnext : ∀ z z' : Y, O.next x z = O.next x z') (b : Ar) :
    MoveBoundary.moveArg O m Vbar VLbar (Function.update p x q) x b =
      (O.under (Function.update p x q)).wideLow m Vbar x * stayCoeff O m x b +
        laterCoeff O m Vbar VLbar p x b := by
  classical
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  obtain ⟨hw, M, hM⟩ := measurable_bounded_later_of_next_const
    (O := O) (m := m) (Vbar := Vbar) (VLbar := VLbar) (p := p) hnext
  unfold MoveBoundary.moveArg WideModel.withStay
  calc
    (∫ z, O.move b x z * (stayExp m.ωr (O.dur b x z) *
          (O.under (Function.update p x q)).wideLow m Vbar x +
        expFactor m.ωr (O.dur b x z) *
          (O.under (Function.update p x q)).wideVL m Vbar VLbar (O.next x z)) ∂O.vol x) =
        ∫ z, O.move b x z * (stayExp m.ωr (O.dur b x z) *
          (O.under (Function.update p x q)).wideLow m Vbar x +
        expFactor m.ωr (O.dur b x z) *
          (O.under p).wideVL m Vbar VLbar (O.next x z)) ∂O.vol x := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : O.rank (O.next x z) < O.rank x
      · rw [wideVL_update_eq_of_rank_lt hO.fits hζ hp hq hz]
      · have hmove : O.move b x z = 0 :=
          (hO.fits (Function.update p x q) hp').move_rank b x hx z (Nat.le_of_not_gt hz)
        simp [hmove]
    _ = (O.under (Function.update p x q)).wideLow m Vbar x * stayCoeff O m x b +
        laterCoeff O m Vbar VLbar p x b := by
      let W := O.under fun _ b' => if b' = b then (1 : ℝ) else 0
      have hW : W.Ok := hO.under_one b
      have hs := WideModel.stay_split hW m b x
        ((O.under (Function.update p x q)).wideLow m Vbar x)
        (p := id) measurable_id (w := fun z =>
          (O.under p).wideVL m Vbar VLbar (O.next x z)) hw hM
      simpa only [W, WideOpen.under, id_eq, stayCoeff, laterCoeff, mul_one] using hs

/-- The stay coefficient is nonnegative for sound open-model data. -/
theorem stayCoeff_nonneg {m : MetricPar} (hO : O.Ok) (hωr : 0 < m.ωr)
    (x : S) (b : Ar) : 0 ≤ stayCoeff O m x b := by
  unfold stayCoeff
  apply integral_nonneg
  intro z
  exact mul_nonneg (hO.move_nonneg b x z)
    (SafeAgents.WideMoveM7.Outer.stayExp_nonneg_of_pos hωr (hO.dur_nonneg b x z))

/-- The later coefficient is nonnegative for every behaviour, including a
nonmeasurable one. -/
theorem laterCoeff_nonneg {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Fits) (hωr : 0 < m.ωr) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    (hVL : ∀ x, 0 ≤ VLbar x) (x : S) (b : Ar) :
    0 ≤ laterCoeff O m Vbar VLbar p x b := by
  have hW : (O.under p).Fits := hO p hp
  unfold laterCoeff
  apply integral_nonneg
  intro z
  exact mul_nonneg
    (mul_nonneg (hW.move_nonneg b x z) (expFactor_pos _ _).le)
    (SafeAgents.WideMoveM7.Outer.wideVL_nonneg_of_fits hW hωr hVL (O.next x z))

/-- The scalar argument of the action value is continuous in a one-state update
when all landings from `x` have the same next state. -/
theorem continuousOn_moveArg_update_of_next_const [DecidableEq S] [Nonempty H]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} (hx : x ∉ O.terminal)
    (hnext : ∀ z z' : Y, O.next x z = O.next x z') (b : Ar) :
    ContinuousOn (fun q => MoveBoundary.moveArg O m Vbar VLbar
      (Function.update p x q) x b) (lawsOn (Finset.univ.toList : List Ar)) := by
  classical
  have hcount : ∀ h, ContinuousOn
      (fun q : Ar → ℝ => O.countAt (O.densAt m) id Vbar q h x
        (O.numbers m Vbar VLbar p)) (lawsOn (Finset.univ.toList : List Ar)) := by
    intro h
    rw [lawsOn_univ_eq_probs, continuousOn_iff_continuous_domRestrict]
    exact continuous_countAt_of_next_const hO hζ h x hnext
  have hlow : ContinuousOn
      (fun q => (O.under (Function.update p x q)).wideLow m Vbar x)
      (lawsOn (Finset.univ.toList : List Ar)) :=
    MoveLowReduction.continuousOn_wideLow_update_of_countAt hO.fits hζ hp₀ h1 hp hcount
  have hcoeff : ContinuousOn (fun q =>
      (O.under (Function.update p x q)).wideLow m Vbar x * stayCoeff O m x b +
        laterCoeff O m Vbar VLbar p x b) (lawsOn (Finset.univ.toList : List Ar)) :=
    (hlow.mul continuousOn_const).add continuousOn_const
  refine hcoeff.congr ?_
  intro q hq
  exact moveArg_update_eq_stayCoeff_add_laterCoeff hO hζ hp hq hx hnext b

/-- The present-stay action value itself is continuous under constant landings.
If the stay coefficient vanishes, the scalar argument is constant.  Otherwise
it is strictly positive, since the present lack and later coefficient are
nonnegative and the present lack is strictly positive. -/
theorem continuousOn_wideQMove_update_of_next_const [DecidableEq S] [Nonempty H]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} (hx : x ∉ O.terminal)
    (hnext : ∀ z z' : Y, O.next x z = O.next x z')
    (hVL : ∀ x, 0 ≤ VLbar x) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  classical
  have harg := continuousOn_moveArg_update_of_next_const
    (Vbar := Vbar) (VLbar := VLbar) hO hζ hp₀ h1 hp hx hnext b
  by_cases hs : stayCoeff O m x b = 0
  · apply MoveBoundary.continuousOn_wideQMove_update_of_const
      (c := laterCoeff O m Vbar VLbar p x b)
    intro q hq
    rw [moveArg_update_eq_stayCoeff_add_laterCoeff hO hζ hp hq hx hnext b,
      hs, mul_zero, zero_add]
  · have hspos : 0 < stayCoeff O m x b :=
      lt_of_le_of_ne (stayCoeff_nonneg hO hωr x b) (Ne.symm hs)
    apply MoveBoundary.continuousOn_wideQMove_update_of_pos harg
    intro q hq
    rw [moveArg_update_eq_stayCoeff_add_laterCoeff hO hζ hp hq hx hnext b]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (SafeAgents.WideMoveM7.Outer.wideLow_pos
        (W := O.under (Function.update p x q)) m Vbar x) hspos)
      (laterCoeff_nonneg hO.fits hωr hp hVL x b)

/-- `FollowsMove` exists for every arbitrary behaviour model whose landing map
is constant at each state.  Neither the behaviour nor its derived numbers need
to be measurable; continuity of the terminal data is not needed either. -/
theorem exists_followsMove_of_next_const [DecidableEq S] [Nonempty H] [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : ∀ x, 0 ≤ VLbar x)
    (hnext : ∀ x z z', O.next x z = O.next x z') :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  apply O.exists_followsMove_of_continuous hO.fits hζ
  intro p hp x hx b
  exact continuousOn_wideQMove_update_of_next_const hO hζ hp₀ hωr h1 hp hx
    (hnext x) hVL b

end SafeAgents.WideOpen.LandingIndependent
