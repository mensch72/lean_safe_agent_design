import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Distributions.Exponential
import Trial.Power.WholeCountWait

/-!
# Trial: random durations

The characterisation of the weighted metric (`WholeMetricIff.lean`, `WholeMetricTop.lean`) is about
moves whose duration takes finitely many values. This file has what is needed for durations with any
law.

* `IsTimeLaw m`: `m` is a measure on the times `[0, ∞)` with at most the mass 1. It is the law of a
  wait on the event that something happens; the mass is the probability of the event.
* `laplace ω m = ∫ e^(−ω t) dm(t)`, the discounted probability, with its rules: it is additive
  (`laplace_add`), multiplicative for independent waits one after the other (`laplace_conv`), and
  larger if by every time the event is at least as likely to have happened (`laplace_mono`).
* `RandTime`: a random duration, a probability on `[0, ∞)`. Random durations form an ordered
  commutative monoid: `d + d'` is the law of the sum of two independent durations (the convolution),
  `d ≤ d'` says that `d'` is stochastically longer, `P(d ≥ t) ≤ P(d' ≥ t)` for every `t`.
* `RandTime.sure d`: the sure duration `d`. `RandTime.disc ω`: the discount `E[e^(−ω D)]`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal

/-! ### Laws of waits -/

/-- **The law of a wait on an event**: a measure on the times `[0, ∞)` with at most the mass 1.

* `m`: the measure on ℝ

The result is a proposition, the conjunction of the fields. -/
structure IsTimeLaw (m : Measure ℝ) : Prop where
  /-- no wait is negative -/
  nonneg : m (Iio 0) = 0
  /-- the mass, the probability of the event, is at most 1 -/
  le_one : m univ ≤ 1

/-- **The discounted probability** `∫ e^(−ω t) dm(t)`, the Laplace transform.

* `ω`: the discount rate
* `m`: the law of the wait

The result is a real. -/
noncomputable def laplace (ω : ℝ) (m : Measure ℝ) : ℝ := ∫ t, discExp ω t ∂m

namespace IsTimeLaw

variable {m m' : Measure ℝ}

/-- such a measure is finite.

* `m`: the measure (implicit)
* `h`: it is the law of a wait

The result is the instance `IsFiniteMeasure m`. -/
theorem finite (h : IsTimeLaw m) : IsFiniteMeasure m := ⟨h.le_one.trans_lt ENNReal.one_lt_top⟩

/-- almost every wait is not negative.

* `m`: the measure (implicit)
* `h`: it is the law of a wait

The result is `0 ≤ t` for almost every `t`. -/
theorem ae_nonneg (h : IsTimeLaw m) : ∀ᵐ t ∂m, 0 ≤ t := by
  have e : {t : ℝ | ¬ 0 ≤ t} = Iio 0 := by ext t; simp
  rw [ae_iff, e]
  exact h.nonneg

/-- a smaller measure is the law of a wait too.

* `m`, `m'`: the measures (implicit)
* `h`: `m` is the law of a wait
* `hle`: `m' ≤ m`

The result is `IsTimeLaw m'`. -/
theorem mono (h : IsTimeLaw m) (hle : m' ≤ m) : IsTimeLaw m' :=
  ⟨le_antisymm ((hle _).trans h.nonneg.le) zero_le, (hle _).trans h.le_one⟩

/-- the discount of a wait is integrable.

* `m`: the measure (implicit)
* `h`: it is the law of a wait
* `ω`: the discount rate (implicit)
* `hω`: `0 ≤ ω`

The result is integrability of `t ↦ e^(−ω t)`. -/
theorem integrable (h : IsTimeLaw m) {ω : ℝ} (hω : 0 ≤ ω) : Integrable (discExp ω) m := by
  have := h.finite
  refine Integrable.of_bound (C := 1) (by unfold discExp; fun_prop) ?_
  filter_upwards [h.ae_nonneg] with t ht
  rw [Real.norm_of_nonneg (show 0 ≤ discExp ω t from (Real.exp_pos _).le)]
  exact WholeCount.discExp_le_one hω ht

/-- the law of two independent waits, one after the other.

* `m`, `m'`: the laws (implicit)
* `h`, `h'`: they are laws of waits

The result is `IsTimeLaw (m ∗ m')`. -/
theorem conv (h : IsTimeLaw m) (h' : IsTimeLaw m') : IsTimeLaw (m ∗ m') := by
  have := h.finite
  have := h'.finite
  constructor
  · rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
    refine measure_mono_null (t := (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0)) (fun z hz => ?_)
      (measure_union_null ?_ ?_)
    · by_contra hc
      simp only [mem_union, mem_prod, mem_Iio, mem_univ, and_true, true_and, not_or, not_lt] at hc
      exact absurd hz (not_lt.2 (add_nonneg hc.1 hc.2))
    · rw [Measure.prod_prod, h.nonneg, zero_mul]
    · rw [Measure.prod_prod, h'.nonneg, mul_zero]
  · rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod]
    exact mul_le_one' h.le_one h'.le_one

end IsTimeLaw

section Laplace

variable {ω : ℝ} {m m' : Measure ℝ}

/-- the discounted probability of a sure wait with the probability `c`.

* `ω`: the discount rate
* `c`: the probability
* `d`: the wait

The result is `laplace ω (c • δ_d) = c e^(−ω d)`. -/
theorem laplace_smul_dirac (ω : ℝ) (c : ℝ≥0∞) (d : ℝ) :
    laplace ω (c • Measure.dirac d) = c.toReal * discExp ω d := by
  rw [laplace, integral_smul_measure, integral_dirac, smul_eq_mul]

/-- **Additive**: the discounted probabilities of two ways that exclude each other add up.

* `ω`: the discount rate (implicit)
* `hω`: `0 ≤ ω`
* `m`, `m'`: the laws of the waits (implicit)
* `h`, `h'`: they are laws of waits

The result is `laplace ω (m + m') = laplace ω m + laplace ω m'`. -/
theorem laplace_add (hω : 0 ≤ ω) (h : IsTimeLaw m) (h' : IsTimeLaw m') :
    laplace ω (m + m') = laplace ω m + laplace ω m' :=
  integral_add_measure (h.integrable hω) (h'.integrable hω)

/-- a multiple of a law.

* `ω`: the discount rate
* `c`: the factor
* `m`: the law of the wait

The result is `laplace ω (c • m) = c * laplace ω m`. -/
theorem laplace_smul (ω : ℝ) (c : ℝ≥0∞) (m : Measure ℝ) :
    laplace ω (c • m) = c.toReal * laplace ω m := by
  rw [laplace, integral_smul_measure, smul_eq_mul]
  rfl

/-- **Multiplicative**: one wait after the other, independent of it, multiplies the discounted
probabilities.

* `ω`: the discount rate
* `m`, `m'`: the laws of the waits
* `[SFinite m]`, `[SFinite m']`: they are sums of finite measures

The result is `laplace ω (m ∗ m') = laplace ω m * laplace ω m'`. -/
theorem laplace_conv (ω : ℝ) (m m' : Measure ℝ) [SFinite m] [SFinite m'] :
    laplace ω (m ∗ m') = laplace ω m * laplace ω m' := by
  rw [laplace, Measure.conv, integral_map (by fun_prop) (by unfold discExp; fun_prop)]
  simp only [WholeCount.discExp_add]
  exact integral_prod_mul _ _

/-- the discounted probability is not negative and at most the probability.

* `ω`: the discount rate (implicit)
* `hω`: `0 ≤ ω`
* `m`: the law of the wait (implicit)
* `h`: it is the law of a wait

The result is `0 ≤ laplace ω m ≤ m(ℝ)`. -/
theorem laplace_mem (hω : 0 ≤ ω) (h : IsTimeLaw m) :
    0 ≤ laplace ω m ∧ laplace ω m ≤ (m univ).toReal := by
  have := h.finite
  refine ⟨integral_nonneg fun t => (Real.exp_pos _).le, ?_⟩
  refine (integral_mono_ae (h.integrable hω) (integrable_const (1 : ℝ)) ?_).trans ?_
  · filter_upwards [h.ae_nonneg] with t ht
    exact WholeCount.discExp_le_one hω ht
  · rw [integral_const, smul_eq_mul, mul_one]
    rfl

/-- **The order of the waits**: if by every time `t` the event is at least as likely to have happened
under `m'` as under `m`, its discounted probability is at least as large.

* `ω`: the discount rate (implicit)
* `hω`: `0 ≤ ω`
* `m`, `m'`: the laws of the waits (implicit)
* `h`, `h'`: they are laws of waits
* `hle`: `m(−∞, t] ≤ m'(−∞, t]` for every `t`

The result is `laplace ω m ≤ laplace ω m'`. -/
theorem laplace_mono (hω : 0 ≤ ω) (h : IsTimeLaw m) (h' : IsTimeLaw m')
    (hle : ∀ t, m (Iic t) ≤ m' (Iic t)) : laplace ω m ≤ laplace ω m' := by
  have := h.finite
  have := h'.finite
  have huniv : m univ ≤ m' univ :=
    le_of_tendsto_of_tendsto' (tendsto_measure_Iic_atTop m) (tendsto_measure_Iic_atTop m') hle
  have key : ∀ μ : Measure ℝ, IsTimeLaw μ →
      ENNReal.ofReal (laplace ω μ) = ∫⁻ u in Ioi 0, μ {a | u ≤ discExp ω a} := fun μ hμ => by
    rw [laplace, ofReal_integral_eq_lintegral_ofReal (hμ.integrable hω)
      (ae_of_all _ fun t => (Real.exp_pos _).le)]
    exact lintegral_eq_lintegral_meas_le μ (ae_of_all _ fun t => (Real.exp_pos _).le)
      (hμ.integrable hω).aemeasurable
  rw [← ENNReal.ofReal_le_ofReal_iff (laplace_mem hω h').1, key m h, key m' h']
  refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
  -- the set is empty, everything, or a half line
  rcases hω.eq_or_lt with rfl | hω
  · have e : {a : ℝ | u ≤ discExp 0 a} = if u ≤ 1 then univ else ∅ := by
      split_ifs with hu1 <;> ext a <;> simp [discExp, hu1]
    rw [e]
    split_ifs
    · exact huniv
    · simp
  · have e : {a : ℝ | u ≤ discExp ω a} = Iic (-(Real.log u) / ω) := by
      ext a
      rw [mem_Iic, le_div_iff₀ hω]
      show u ≤ Real.exp (-(ω * a)) ↔ _
      rw [← Real.log_le_iff_le_exp hu]
      constructor <;> intro h <;> linarith
    rw [e]
    exact hle _

end Laplace

/-! ### Random durations -/

/-- **A random duration**: a probability on the times `[0, ∞)`. -/
@[ext] structure RandTime where
  /-- the law of the duration, a measure on ℝ -/
  law : Measure ℝ
  /-- it gives no weight to negative times -/
  nonneg : law (Iio 0) = 0
  /-- it is a probability -/
  mass : law univ = 1

namespace RandTime

/-- the law of a random duration is the law of a wait.

* `d`: the random duration

The result is `IsTimeLaw d.law`. -/
theorem isTimeLaw (d : RandTime) : IsTimeLaw d.law := ⟨d.nonneg, d.mass.le⟩

/-- the law of a random duration is a probability measure.

* `d`: the random duration

The result is the instance `IsProbabilityMeasure d.law`. -/
instance (d : RandTime) : IsProbabilityMeasure d.law := ⟨d.mass⟩

/-- **The sure duration `d`** (0 for a negative number).

* `d`: the duration

The result is a random duration, the point mass at `d`. -/
noncomputable def sure (d : ℝ) : RandTime where
  law := Measure.dirac (max d 0)
  nonneg := by simp
  mass := by simp

/-- the law of the sure duration.

* `d`: the duration (implicit)
* `hd`: it is not negative

The result is `(sure d).law = δ_d`. -/
theorem law_sure {d : ℝ} (hd : 0 ≤ d) : (sure d).law = Measure.dirac d := by
  show Measure.dirac (max d 0) = _
  rw [max_eq_left hd]

/-- no wait: the sure duration 0. -/
noncomputable instance : Zero RandTime := ⟨sure 0⟩

/-- **One duration after the other**: the law of the sum of two independent durations. -/
noncomputable instance : Add RandTime where
  add d d' :=
    { law := d.law ∗ d'.law
      nonneg := (d.isTimeLaw.conv d'.isTimeLaw).nonneg
      mass := measure_univ }

/-- the law of the duration 0.

The result is `(0 : RandTime).law = δ_0`. -/
theorem law_zero : (0 : RandTime).law = Measure.dirac 0 := law_sure le_rfl

/-- the law of a sum.

* `d`, `d'`: the durations

The result is `(d + d').law = d.law ∗ d'.law`. -/
theorem law_add (d d' : RandTime) : (d + d').law = d.law ∗ d'.law := rfl

/-- **Random durations form a commutative monoid.** -/
noncomputable instance : AddCommMonoid RandTime where
  add_assoc d d' d'' := RandTime.ext (Measure.conv_assoc _ _ _)
  zero_add d := RandTime.ext (by rw [law_add, law_zero, Measure.dirac_zero_conv])
  add_zero d := RandTime.ext (by rw [law_add, law_zero, Measure.conv_dirac_zero])
  add_comm d d' := RandTime.ext (Measure.conv_comm _ _)
  nsmul := nsmulRec

/-- **The stochastic order**: `d ≤ d'` if for every time `t` it is at least as likely for `d'` as for
`d` that at least the time `t` passes. -/
instance : PartialOrder RandTime where
  le d d' := ∀ t, d.law (Ici t) ≤ d'.law (Ici t)
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' t := (h t).trans (h' t)
  le_antisymm d d' h h' :=
    RandTime.ext (Measure.ext_of_Ici _ _ fun t => le_antisymm (h t) (h' t))

/-- no random duration is shorter than no wait.

* `d`: the duration

The result is `0 ≤ d`. -/
protected theorem zero_le (d : RandTime) : 0 ≤ d := fun t => by
  rw [law_zero, Measure.dirac_apply' _ measurableSet_Ici]
  rcases le_or_gt t 0 with ht | ht
  · have e : d.law (Ici t) = 1 := by
      have h0 : d.law (Ici t)ᶜ = 0 := by
        rw [compl_Ici]
        exact measure_mono_null (Iio_subset_Iio ht) d.nonneg
      exact (prob_compl_eq_zero_iff measurableSet_Ici).1 h0
    rw [e]
    exact indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le) _
  · rw [indicator_of_notMem (by simpa using ht)]
    exact zero_le

/-- two sure durations one after the other.

* `d`, `d'`: the durations (implicit)
* `hd`, `hd'`: they are not negative

The result is `sure (d + d') = sure d + sure d'`. -/
theorem sure_add {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') : sure (d + d') = sure d + sure d' :=
  RandTime.ext (by rw [law_add, law_sure (add_nonneg hd hd'), law_sure hd, law_sure hd',
    Measure.dirac_conv_dirac])

/-- a sure duration that is not 0 is longer than no wait.

* `d`: the duration (implicit)
* `hd`: it is positive

The result is `0 < sure d`. -/
theorem sure_pos {d : ℝ} (hd : 0 < d) : 0 < sure d := by
  refine lt_of_le_of_ne (RandTime.zero_le _) fun h => ?_
  have e : (sure d).law {0} = (0 : RandTime).law {0} := by rw [h]
  rw [law_zero, law_sure hd.le, Measure.dirac_apply' _ (measurableSet_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    indicator_of_notMem (by simpa using hd.ne'), indicator_of_mem (mem_singleton _)] at e
  exact zero_ne_one e

/-- **The discount of a random duration**, `E[e^(−ω D)]`.

* `ω`: the discount rate
* `d`: the random duration

The result is a real. -/
noncomputable def disc (ω : ℝ) (d : RandTime) : ℝ := laplace ω d.law

/-- the discount of a sure duration.

* `ω`: the discount rate
* `d`: the duration (implicit)
* `hd`: it is not negative

The result is `disc ω (sure d) = e^(−ω d)`. -/
theorem disc_sure (ω : ℝ) {d : ℝ} (hd : 0 ≤ d) : disc ω (sure d) = discExp ω d := by
  rw [disc, law_sure hd, laplace, integral_dirac]

/-- the discount of two independent durations is the product.

* `ω`: the discount rate
* `d`, `d'`: the durations

The result is `disc ω (d + d') = disc ω d * disc ω d'`. -/
theorem disc_add (ω : ℝ) (d d' : RandTime) : disc ω (d + d') = disc ω d * disc ω d' :=
  laplace_conv ω _ _

/-- the discount of a random duration is positive and at most 1.

* `ω`: the discount rate (implicit)
* `hω`: `0 ≤ ω`
* `d`: the duration

The result is `0 < disc ω d ≤ 1`. -/
theorem disc_mem {ω : ℝ} (hω : 0 ≤ ω) (d : RandTime) : 0 < disc ω d ∧ disc ω d ≤ 1 := by
  refine ⟨integral_exp_pos (d.isTimeLaw.integrable hω), ?_⟩
  have h := (laplace_mem hω d.isTimeLaw).2
  rwa [d.mass, ENNReal.toReal_one] at h

/-- the discount of a duration that is not 0 is below 1.

* `ω`: the discount rate (implicit)
* `hω`: `0 < ω`
* `d`: the duration (implicit)
* `hd`: it is longer than no wait

The result is `disc ω d < 1`. -/
theorem disc_lt_one {ω : ℝ} (hω : 0 < ω) {d : RandTime} (hd : 0 < d) : disc ω d < 1 := by
  refine lt_of_le_of_ne (disc_mem hω.le d).2 fun h => hd.ne' ?_
  -- the discount is 1 almost everywhere, so the duration is 0 almost everywhere
  have hi := d.isTimeLaw.integrable hω.le
  have h1 : ∫ t, (1 - discExp ω t) ∂d.law = 0 := by
    rw [integral_sub (integrable_const _) hi, integral_const, smul_eq_mul, mul_one]
    show (d.law univ).toReal - disc ω d = 0
    rw [d.mass, h, ENNReal.toReal_one, sub_self]
  have h2 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [d.isTimeLaw.ae_nonneg] with t ht
    exact sub_nonneg.2 (WholeCount.discExp_le_one hω.le ht))
      ((integrable_const (1 : ℝ)).sub hi)).1 h1
  have h3 : ∀ᵐ t ∂d.law, t = 0 := by
    filter_upwards [h2] with t ht
    have e : Real.exp (-(ω * t)) = 1 := by
      have : 1 - Real.exp (-(ω * t)) = 0 := ht
      linarith
    have e2 : ω * t = 0 := by simpa using e
    exact (mul_eq_zero.1 e2).resolve_left hω.ne'
  refine RandTime.ext ?_
  have e4 : d.law.map (fun t => t) = d.law.map (fun _ => (0 : ℝ)) := Measure.map_congr h3
  rw [show (fun t : ℝ => t) = id from rfl, Measure.map_id, Measure.map_const, d.mass,
    one_smul] at e4
  rw [law_zero, e4]

end RandTime

end SafeAgents
