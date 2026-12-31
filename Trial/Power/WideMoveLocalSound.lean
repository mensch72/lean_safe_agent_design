import Trial.Power.WideMoveScoreContinuity
import Trial.Power.WideMoveLocal

set_option maxHeartbeats 1600000

/-!
# Local fixed points for the stay-inclusive Move rule

The actual Move score is not globally continuous.  All number-theoretic arguments use
`WideMovePick.baseRule`, while the fixed-point law uses `WideMoveBridge.rule`.  On sound
numbers the existing stay/later continuity theorem supplies exactly the missing local
continuity of the actual score.
-/

namespace SafeAgents.WideMoveM10

open MeasureTheory WideGrid Constrained Set Filter
open WideOpen (probs)
open SafeAgents WideRule WideOpen WideMoveBridge WideMovePick

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype A] [Fintype H] [Fintype Ar] [Nonempty H] [Nonempty Ar]

variable (O : WideOpen H A Ar J S Y) (m : MetricPar)
variable {Vbar : H → S → ℝ} {VLbar : S → ℝ}
variable {u : (Option H ⊕ Empty) × S → ℝ}

/-- The Move bridge score is measurable without any positivity restriction. -/
theorem measurable_score (b : Ar) :
    Measurable fun v : (Unit → ℝ) × (Bool × Ar → ℝ) × (Ar → ℝ) =>
      (rule O m).score v.1 v.2.1 v.2.2 b := by
  change Measurable fun v : (Unit → ℝ) × (Bool × Ar → ℝ) × (Ar → ℝ) =>
    Real.log 2 * (m.β * levelL m.η (v.1 () * v.2.1 (false, b) + v.2.1 (true, b)))
  refine measurable_const.mul (measurable_const.mul ?_)
  change Measurable fun v : (Unit → ℝ) × (Bool × Ar → ℝ) × (Ar → ℝ) =>
    -(1 / m.η) * (Real.log (v.1 () * v.2.1 (false, b) + v.2.1 (true, b)) / Real.log 2)
  refine measurable_const.mul ((Real.measurable_log.comp ?_).div_const _)
  fun_prop

/-- On sound numbers the actual Move score is continuous in the present law. -/
theorem continuous_score_of_sound (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hη : m.η ≠ 0) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hu : WideRule.Sound u) (x : S) (b : Ar) :
    Continuous fun q : probs Ar => (rule O m).score
      ((own O m).own x (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x))
      ((rule O m).mean m id u x) ((rule O m).value m id u x) b := by
  classical
  let R := baseRule O m
  have hR : R.Ok := baseRule_ok hO m
  by_cases hx : x ∈ O.terminal
  · let q₀ : probs Ar := WideRule.nonempty_probs.some
    have hl : ∀ q : probs Ar, WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x =
        WideRule.levels m ((rule O m).present m Vbar VLbar q₀.1 u) x := by
      intro q
      apply WideRule.levels_congr
      intro k
      exact WideRule.present_end (R := R) hR.lowers hx k
    have hconst : (fun q : probs Ar => (rule O m).score
        ((own O m).own x (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x))
        ((rule O m).mean m id u x) ((rule O m).value m id u x) b) =
        fun _ => (rule O m).score
          ((own O m).own x (WideRule.levels m ((rule O m).present m Vbar VLbar q₀.1 u) x))
          ((rule O m).mean m id u x) ((rule O m).value m id u x) b := by
      funext q
      rw [hl q]
    rw [hconst]
    exact continuous_const
  · let arg : probs Ar → ℝ := fun q =>
      (own O m).own x (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x) () *
        (rule O m).mean m id u x (false, b) + (rule O m).mean m id u x (true, b)
    let split : probs Ar → ℝ := fun q =>
      O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q.1 h x (ofMetric u)) *
        R.stayPart m x b + R.laterPart m u x b
    have harg : ∀ q, arg q = split q := by
      intro q
      dsimp [arg, split]
      rw [WideMoveLocal.scoreMean_eq_integral hO hη hu q.1 x b]
      exact WideRule.stay_split hR hu x b _
    have hlevel : Continuous fun q : probs Ar => levelL m.η (split q) := by
      simpa only [split, R, WideMovePick.baseRule, WideMoveBridge.rule] using
        (WideMoveM7.continuous_levelL_staySplit_of_sound (R := R) hR hζ hp hωr
          hV h1 hu x hx b)
    change Continuous fun q : probs Ar => Real.log 2 * (m.β * levelL m.η (arg q))
    simp only [harg]
    exact continuous_const.mul (continuous_const.mul hlevel)

/-- The actual own law is continuous in the present law on sound numbers. -/
theorem continuous_ownLaw_of_sound (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hη : m.η ≠ 0) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hu : WideRule.Sound u) (x : S) (b : Ar) :
    Continuous fun q : probs Ar => (rule O m).ownLaw (own O m) m
      (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x) u x b := by
  refine (continuous_expLaw b).comp (continuous_pi fun c => ?_)
  exact continuous_score_of_sound O m hO hζ hp hωr hη hV h1 hVL h0 hu x c

/-- The actual own law at fixed present probabilities is measurable in the state. -/
theorem measurable_ownLaw_of_sound (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (hu : WideRule.Sound u) (q : probs Ar) (b : Ar) :
    Measurable fun x => (rule O m).ownLaw (own O m) m
      (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x) u x b := by
  classical
  let R := baseRule O m
  have hR : R.Ok := baseRule_ok hO m
  have h2 : Measurable fun x => WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x :=
    WideRule.measurable_levels (R := R) hR hζ hp hV h1 hVL hu q
  refine (continuous_expLaw b).measurable.comp (measurable_pi_iff.2 fun c => ?_)
  exact (measurable_score O m c).comp (g := fun v : (Unit → ℝ) × (Bool × Ar → ℝ) × (Ar → ℝ) =>
      (rule O m).score v.1 v.2.1 v.2.2 c) (f := fun x : S =>
        ((own O m).own x (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x),
          (rule O m).mean m id u x, (rule O m).value m id u x))
    ((measurable_pi_iff.2 fun d => ((own_ok O hO m).own_meas d).comp
      (measurable_id.prodMk h2)).prodMk
      ((measurable_pi_iff.2 fun i => (WideRule.tame_mean hR hu i).meas).prodMk
        (measurable_pi_iff.2 fun b => (WideRule.tame_value hR hu b).meas)))

/-- At each state some probabilities are picked, using only local score continuity. -/
theorem exists_pickedAt_of_sound (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hη : m.η ≠ 0) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hu : WideRule.Sound u) (x : S) :
    ∃ q : probs Ar, (rule O m).PickedAt (own O m) m Vbar VLbar u x q := by
  classical
  let R := baseRule O m
  have hR : R.Ok := baseRule_ok hO m
  have hL : Continuous fun q : probs Ar =>
      WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x :=
    WideRule.continuous_levels (R := R) hR hζ hp hωr hV h1 hVL h0 hu x
  have hF := fun b => continuous_ownLaw_of_sound O m hO hζ hp hωr hη hV h1 hVL h0 hu x b
  have h01 := fun q : probs Ar => WideRule.ownLaw_prob (R := rule O m) (o := own O m)
    (m := m) (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x) u x
  generalize hf : (fun q : Ar → ℝ => WideRule.levels m ((rule O m).present m Vbar VLbar q u) x) = f
  have hf' : ∀ q, WideRule.levels m ((rule O m).present m Vbar VLbar q u) x = f q :=
    fun q => congrFun hf q
  simp only [hf'] at hL hF h01
  obtain ⟨q, hq, h⟩ := WideRule.exists_fixed_pick h01 hF
    ((own O m).crit.map fun c (q : probs Ar) => c (f q)) fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact ((own_ok O hO m).crit_cont c' hc').comp hL
  refine ⟨q, ?_, fun q' hq' => ?_⟩
  · unfold WideRule.SolvesAt
    rw [hf']
    exact hq
  · have h3 := hq'.prob
    unfold WideRule.SolvesAt at hq'
    rw [hf'] at hq'
    simp only [hf']
    refine (Constrained.atLeast_map (f := f) q.1 q' (own O m).crit).2 ?_
    refine (Constrained.atLeast_map (f := f) q.1 q' (own O m).crit).1 ?_
    exact h ⟨q', h3⟩ hq'

end SafeAgents.WideMoveM10
