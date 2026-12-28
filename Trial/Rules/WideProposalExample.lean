import Trial.Rules.WideProposalPlay
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# An example of the rule with limits on a continuum: a crate and a nesting ground

A person lets a crate slide down to a shore. The shore is one unit long, and its left half is a
nesting ground, where a crate does harm. The crate starts at some point `x` along the shore. The
robot can push or let it slide. If it pushes, the crate arrives after one minute instead of two, but
it drifts towards the side where it started: it lands at `y` with the density
`1 + (1 − 2x)(1 − 2y)`, and with the density 1 if nobody pushes (`drift`). The person gains 1 when
the crate arrives, discounted at the rate `ρ`.

So pushing saves a minute everywhere, but on the left it makes harm likelier, and on the right less
likely: the crate lands on the nesting ground with the chance `1/2 + (1 − 2x)/4` if the robot
pushes, and with the chance 1/2 if not (`integral_drift_left`).

* **`crate_rule`**: a robot that obeys the rule with limits pushes with the probability
  `1/(1 + exp(b_R·(1 − 2x)/4 − α·(e^{−ρ} − e^{−2ρ})))`. This is a logistic curve in the place `x`.
  It does not depend on the way to find the chance of harm, nor on the other three limits, since the
  two actions do not differ in what these read.
* `crate_ok`: the example meets all conditions of `Trial/Rules/WideProposal.lean`. So this behaviour
  is the limit of those on ever finer grids.

The robot pushes with a probability above 1/2 exactly where `b_R·(1 − 2x)/4 < α·(e^{−ρ} − e^{−2ρ})`.

Definitions: `drift`, `shore`, `crate`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Filter Set
open Responsibility (lmin lmax)

namespace WideProposal

/-- **The density of the place where the crate lands**, by the place where it starts.

* `b`: whether the robot pushes
* `x`, `y`: the places where the crate starts and lands

The result is a real. -/
noncomputable def drift (b : Bool) (x y : ℝ) : ℝ := if b then 1 + (1 - 2 * x) * (1 - 2 * y) else 1

/-- The density is continuous in both places.

* `b`: whether the robot pushes

The result is a continuity. -/
theorem continuous_drift (b : Bool) : Continuous fun q : ℝ × ℝ => drift b q.1 q.2 := by
  cases b
  · exact continuous_const
  · show Continuous fun q : ℝ × ℝ => 1 + (1 - 2 * q.1) * (1 - 2 * q.2)
    fun_prop

/-- The density is not negative along the shore.

* `b`: whether the robot pushes
* `x`, `y`: the places where the crate starts and lands

The result is an inequality. -/
theorem drift_nonneg (b : Bool) (x y : unitInterval) : 0 ≤ drift b x y := by
  cases b
  · exact zero_le_one
  · show 0 ≤ 1 + (1 - 2 * (x : ℝ)) * (1 - 2 * (y : ℝ))
    have hx := x.2.1
    have hx' := x.2.2
    have hy := y.2.1
    have hy' := y.2.2
    nlinarith [mul_nonneg hx hy, mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hy')]

/-- An integral over the points of the unit interval is one over real numbers.

* `f`: the function

The result is an equality. -/
theorem integral_unit (f : ℝ → ℝ) : ∫ y : unitInterval, f y = ∫ y in (0 : ℝ)..1, f y := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc f

/-- The integral of the density up to a point.

* `b`: whether the robot pushes
* `x`: the place where the crate starts
* `c`: the point

The result is an equality. -/
theorem integral_drift_to (b : Bool) (x c : ℝ) : ∫ y in (0 : ℝ)..c, drift b x y =
    c + if b then (1 - 2 * x) * (c - c ^ 2) else 0 := by
  cases b
  · simp [drift]
  · have h : ∀ y ∈ uIcc (0 : ℝ) c,
        HasDerivAt (fun y : ℝ => y + (1 - 2 * x) * (y - y ^ 2)) (drift true x y) y := fun y _ => by
      refine ((hasDerivAt_id y).add (((hasDerivAt_id y).sub (hasDerivAt_pow 2 y)).const_mul
        (1 - 2 * x))).congr_deriv ?_
      simp [drift]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((continuous_drift true).comp (Continuous.prodMk_right x)).continuousOn.intervalIntegrable]
    simp

/-- The density adds up to 1.

* `b`: whether the robot pushes
* `x`: the place where the crate starts

The result is an equality. -/
theorem integral_drift (b : Bool) (x : ℝ) : ∫ y : unitInterval, drift b x y = 1 := by
  rw [integral_unit (drift b x), integral_drift_to]
  cases b <;> simp

/-- **The chance that the crate lands on the left half**: 1/2 if the robot lets it slide, and
`1/2 + (1 − 2x)/4` if it pushes.

* `b`: whether the robot pushes
* `x`: the place where the crate starts

The result is an equality. -/
theorem integral_drift_left (b : Bool) (x : ℝ) :
    ∫ y : unitInterval, drift b x y * (if (y : ℝ) ≤ 1 / 2 then 1 else 0) =
      1 / 2 + if b then (1 - 2 * x) / 4 else 0 := by
  rw [integral_unit fun y => drift b x y * if y ≤ 1 / 2 then 1 else 0,
    intervalIntegral.integral_of_le zero_le_one]
  have h : (fun y : ℝ => drift b x y * if y ≤ 1 / 2 then 1 else 0) =
      (Iic (1 / 2 : ℝ)).indicator (drift b x) := funext fun y => by
    by_cases hy : y ≤ 1 / 2
    · rw [indicator_of_mem (show y ∈ Iic (1 / 2 : ℝ) from hy) (drift b x), ite_eq_left hy, mul_one]
    · rw [indicator_of_notMem (show y ∉ Iic (1 / 2 : ℝ) from hy) (drift b x), ite_eq_right hy,
        mul_zero]
  rw [h, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_drift_to]
  cases b
  · rfl
  · show 1 / 2 + (1 - 2 * x) * (1 / 2 - (1 / 2) ^ 2) = 1 / 2 + (1 - 2 * x) / 4
    ring

/-! ## The model and the data of the rule -/

/-- **The model**: the crate starts at a point of the shore, makes one move, and lands. One person
is there, who aims at nothing. -/
noncomputable def shore : WideOpen Unit Empty Bool Unit (unitInterval × Fin 2) unitInterval where
  terminal := {x | x.2 = 0}
  border := {x | (x.1 : ℝ) = 1 / 2}
  next _ y := (y, 0)
  vol _ := volume
  actW _ a := a.elim
  humans _ := 1
  aimIf _ _ _ b x y := drift b x.1 y
  move b x y := drift b x.1 y
  dur b _ _ := if b then 1 else 2
  rank x := x.2

/-- **The data of the rule**: the person gains 1 on arrival, the left half of the shore is harmful,
and there is neither a goal nor an outcome that an overseer wants to prevent.

* `ρ`: the rate at which the person discounts the gain

The result is a list of data for the rule. -/
noncomputable def crate (ρ : ℝ) :
    WideProposal Unit Empty Bool Unit (unitInterval × Fin 2) unitInterval Unit Unit Unit Empty
      Unit where
  model := shore
  belief _ _ := 1
  given _ := shore.move
  gain _ _ := 1
  rate := ρ
  edgeGain _ _ := 0
  goal _ := ()
  aimed _ := shore.move
  met _ := ∅
  enough _ := 0
  ordered _ := shore.move
  cells c := c.elim
  harmful := {x | (x.1 : ℝ) ≤ 1 / 2}
  may _ := shore.move
  refAt _ := 0
  capAt _ := 0

/-- The density is continuous in the state and the landing.

* `b`: whether the robot pushes

The result is a continuity. -/
theorem shore_cont (b : Bool) :
    Continuous fun q : (unitInterval × Fin 2) × unitInterval => shore.move b q.1 q.2 :=
  (continuous_drift b).comp (f := fun q : (unitInterval × Fin 2) × unitInterval =>
    ((q.1.1 : ℝ), (q.2 : ℝ))) (by fun_prop)

/-- The move lowers the number of moves that are left.

* `x`, `hx`: a state where the model goes on
* `y`: the landing

The result is that the rank of the next state is lower. -/
theorem shore_rank {x : unitInterval × Fin 2} (hx : x ∉ shore.terminal) (y : unitInterval) :
    ¬ shore.rank x ≤ shore.rank (shore.next x y) := fun h =>
  hx (Fin.ext (Nat.le_zero.1 h))

/-- The states where the model ends are separate from the others. -/
theorem shore_clopen : IsClopen shore.terminal :=
  (isClopen_discrete ({0} : Set (Fin 2))).preimage continuous_snd

/-- The model meets the conditions. -/
theorem shore_ok : shore.Ok where
  lands :=
    { steady := Steady.const volume
      next_meas := fun _ => (continuous_id.prodMk continuous_const).measurable
      next_cont := fun _ => Eventually.of_forall fun _ =>
        (continuous_snd.prodMk continuous_const).continuousAt
      next_null := fun _ => by
        have h : ∀ᵐ y : unitInterval, y ≠ ⟨1 / 2, by norm_num, by norm_num⟩ :=
          measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
        filter_upwards [h] with y hy
        exact fun h' => hy (Subtype.ext h') }
  end_border := shore_clopen.frontier_eq.subset.trans (empty_subset _)
  end_meas := shore_clopen.isClosed.measurableSet
  actW_pos _ a := a.elim
  humans_pos _ := one_pos
  aim_nonneg _ _ _ b x y := drift_nonneg b x.1 y
  aim_cont _ _ b := (shore_cont b).comp continuous_snd
  aim_le _ _ _ b x _ := (integral_drift b x.1).le
  aim_rank _ _ _ b x hx y h := absurd h (shore_rank hx y)
  move_nonneg b x y := drift_nonneg b x.1 y
  move_cont := shore_cont
  move_prob b x _ := integral_drift b x.1
  move_rank b x hx y h := absurd h (shore_rank hx y)
  dur_nonneg b _ _ := by cases b <;> norm_num [shore]
  dur_cont _ := continuous_const
  rank_lt := ⟨2, fun x => x.2.2⟩

/-- **The example meets the conditions** of the rule with limits.

* `ρ`: the rate at which the person discounts the gain

The result is the list of conditions. -/
theorem crate_ok (ρ : ℝ) : (crate ρ).Ok := by
  have hc : ∀ c : ℝ, Tame shore.border fun _ => c := fun c =>
    Tame.of_continuous continuous_const _
  have hpos : Continuous fun x : unitInterval × Fin 2 => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact
    { model := shore_ok
      belief_tame := fun _ => hc 1
      given_cont := fun _ => shore_cont
      given_rank := fun _ => shore_ok.move_rank
      gain_tame := fun _ => hc 1
      edge_tame := fun _ => hc 0
      goal_meas := fun _ => by simp [crate]
      goal_border := fun _ => by simp [crate]
      aimed_cont := fun _ => shore_cont
      aimed_rank := fun _ => shore_ok.move_rank
      met_meas := fun _ => MeasurableSet.empty
      met_border := fun _ => by simp [crate]
      enough_tame := hc 0
      ordered_cont := fun _ => shore_cont
      ordered_rank := fun _ => shore_ok.move_rank
      cells_meas := fun c => c.elim
      cells_border := fun c => c.elim
      harmful_meas := (isClosed_le hpos continuous_const).measurableSet
      harmful_border := frontier_le_subset_eq hpos continuous_const
      may_cont := fun _ => shore_cont
      may_rank := fun _ => shore_ok.move_rank
      ref_tame := hc 0
      cap_tame := hc 0 }

/-! ## What the robot does -/

variable {ρ : ℝ} {l : Limits Bool} {m : MetricPar} {φ : unitInterval × Fin 2 → Bool → ℝ}
  {w : Column Unit Unit Empty × (unitInterval × Fin 2) → ℝ}

/-- The chance of harm after each action, for all four ways to find it.

* `ρ`: the rate at which the person discounts the gain (implicit)
* `l`: the parameters of the rule (implicit)
* `φ`: the robot's behaviour (implicit)
* `w`: the numbers that are found backwards, at each state (implicit)
* `hw`: they belong to the robot's behaviour
* `x`: the place where the crate starts
* `b`: whether the robot pushes
* `h`: the way to find the chance of harm

The result is an equality. -/
theorem crate_harmAfter (hw : (crate ρ).IsNumbers l id φ w) (x : unitInterval) (b : Bool)
    (h : Harm) : (crate ρ).harmAfter id w (x, 1) b h =
      1 / 2 + if b then (1 - 2 * (x : ℝ)) / 4 else 0 := by
  have h1 : ∫ y : unitInterval, drift b x y * w (.harm, (y, 0)) =
      1 / 2 + if b then (1 - 2 * (x : ℝ)) / 4 else 0 := by
    rw [← integral_drift_left b x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show drift b x y * w (.harm, (y, 0)) = _
    rw [hw.harm (y, 0), ite_eq_left (show ((y, 0) : unitInterval × Fin 2) ∈ (crate ρ).model.terminal
      from rfl)]
    rfl
  have h2 : ∀ f : Unit → ℝ, lmax f Finset.univ.toList = f () ∧ lmin f Finset.univ.toList = f () :=
    fun f => by
      rw [Finset.univ_unique, Finset.toList_singleton]
      exact ⟨rfl, rfl⟩
  cases h
  exacts [h1, h1, (h2 _).1.trans h1, (h2 _).2.trans h1]

/-- What the person can expect to gain after each action.

* `ρ`, `l`, `φ`, `w`, `hw`, `x`, `b`: as in `crate_harmAfter`

The result is an equality. -/
theorem crate_assist (hw : (crate ρ).IsNumbers l id φ w) (x : unitInterval) (b : Bool) :
    (crate ρ).assist id w (x, 1) b = Real.exp (-(ρ * if b then 1 else 2)) := by
  have h1 : ∀ y : unitInterval, w (.gain (), (y, 0)) + w (.utility (), (y, 0)) = 1 := fun y => by
    rw [hw.gain, hw.utility, ite_eq_left (show ((y, 0) : unitInterval × Fin 2) ∈
      (crate ρ).model.terminal from rfl)]
    exact add_zero 1
  show ∑ _ : Unit, (1 : ℝ) * ∫ y : unitInterval, drift b x y *
    (expFactor ρ (if b then 1 else 2) * (w (.gain (), (y, 0)) + w (.utility (), (y, 0)))) = _
  simp only [h1, mul_one, one_mul, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul]
  rw [integral_mul_const, integral_drift, one_mul]
  rfl

/-- Both actions have the same value in the metric.

* `m`: the parameters of the metric (implicit)
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `x`: the place where the crate starts
* `b`: whether the robot pushes

The result is an equality. -/
theorem crate_value (hφ : WideOpen.IsBehaviour φ) (x : unitInterval) (b : Bool) :
    (shore.under φ).wideQ m (fun _ _ => 1) (fun _ => 1) (x, 1) b = levelL m.η 1 := by
  refine congrArg (levelL m.η) ?_
  show ∫ y : unitInterval, drift b x y * (shore.under φ).wideVL m (fun _ _ => 1) (fun _ => 1) (y, 0)
    = 1
  have h : ∀ y : unitInterval,
      (shore.under φ).wideVL m (fun _ _ => 1) (fun _ => 1) (y, 0) = 1 := fun y =>
    WideModel.wideVL_end (shore_ok.fits φ hφ) _ _ (show ((y, 0) : unitInterval × Fin 2) ∈
      shore.terminal from rfl)
  simp only [h, mul_one]
  exact integral_drift b x

/-- Neither action meets a goal, as there is none.

* `ρ`, `l`, `φ`, `w`, `hw`, `x`, `b`: as in `crate_harmAfter`

The result is an equality. -/
theorem crate_reach (hw : (crate ρ).IsNumbers l id φ w) (x : unitInterval) (b : Bool) :
    (crate ρ).reach id w (x, 1) b = 0 := by
  have h : ∀ y : unitInterval, w (.attain (), (y, 0)) = 0 := fun y => by
    rw [hw.attain, ite_eq_right (show ((y, 0) : unitInterval × Fin 2) ∉ (crate ρ).met () from
      notMem_empty _), ite_eq_left (show ((y, 0) : unitInterval × Fin 2) ∈
        (crate ρ).model.terminal from rfl)]
  show ∫ y : unitInterval, drift b x y * w (.attain (), (y, 0)) = 0
  simp only [h, mul_zero, integral_zero]

/-- Neither action takes anything from the overseer.

* `ρ`, `l`, `w`, `x`, `b`: as in `crate_harmAfter`

The result is an equality. -/
theorem crate_lost (x : unitInterval) (b : Bool) :
    (crate ρ).lostAfter l id w (x, 1) b = 0 := by
  show ∫ y : unitInterval, drift b x y * lostFor l.power l.floor
    (fun c : Empty => w (.canPrevent c, (y, 0))) = 0
  simp only [lostFor, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, integral_zero]

/-- **What the robot does**: it pushes with a probability that is a logistic function of the place
where the crate starts.

* `ρ`: the rate at which the person discounts the gain (implicit)
* `l`: the parameters of the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `φ`, `hφ`: the robot's behaviour; it obeys the rule
* `x`: the place where the crate starts

The result is an equality. -/
theorem crate_rule (hφ : (crate ρ).Obeys l m (fun _ _ => 1) (fun _ => 1) φ) (x : unitInterval) :
    φ (x, 1) true = 1 / (1 + Real.exp (l.weights.harm * ((1 - 2 * (x : ℝ)) / 4) -
      l.weights.alpha * (Real.exp (-ρ) - Real.exp (-(2 * ρ))))) := by
  obtain ⟨hb, w, hw, h⟩ := hφ
  have hx : ((x, 1) : unitInterval × Fin 2) ∉ (crate ρ).model.terminal := fun h' => by
    have h2 : (1 : Fin 2) = 0 := h'
    exact absurd h2 (by decide)
  have h1 := h (x, 1) hx
  set Q := ((crate ρ).model.under φ).wideQ m (fun _ _ => 1) (fun _ => 1) (x, 1) with hQ
  have h2 : ∀ b, Q b = levelL m.η 1 := fun b => crate_value hb x b
  have h5 : (crate ρ).score l id w (x, 1) Q false - (crate ρ).score l id w (x, 1) Q true =
      l.weights.harm * ((1 - 2 * (x : ℝ)) / 4) -
        l.weights.alpha * (Real.exp (-ρ) - Real.exp (-(2 * ρ))) := by
    unfold score
    rw [h2, h2, crate_lost, crate_lost, crate_reach hw, crate_reach hw, crate_harmAfter hw,
      crate_harmAfter hw, crate_assist hw, crate_assist hw]
    simp only [ite_true, mul_one, Bool.false_eq_true, ite_false]
    rw [mul_comm ρ 2]
    ring
  rw [h1, expLaw_of (Finset.mem_univ true), Fintype.sum_bool, ← h5, Real.exp_sub]
  have h6 := Real.exp_pos ((crate ρ).score l id w (x, 1) Q true)
  field_simp

end WideProposal

end SafeAgents
