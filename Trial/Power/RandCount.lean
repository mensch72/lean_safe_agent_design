import Trial.Power.RandTime
import Trial.Power.WholeCountIff

/-!
# Trial: the count where the time of arrival may have any law

The axioms (V0) to (V6) of `WholeCountAxioms.lean` are stated for hierarchies whose random waits
take finitely many values. Here the law of the time until a waypoint is any measure on `[0, ∞)` with
at most the mass 1 (`IsTimeLaw`), its mass being the probability to reach the waypoint. What a count
reads of a waypoint is then a `TimeDatum`: the weight of the action, the volume, the law of the time
of arrival, and the count after the waypoint.

`TimeCountAxioms Φ` are the same axioms for a function `Φ` of the multiset of these data, with one
change: "a longer wait does not count more", (V4), is asked for random times,

* `sooner`: if by every time the arrival is at least as likely, the waypoint does not count less.

**The theorem** (`timeCount_iff`): `Φ` meets the axioms if and only if there are `ζ > 0` and `ω ≥ 0`
with `Φ = 1 + ∑ v^(1−ζ) (∫ e^(−ω t) dμ(t))^ζ x` on all good data (`timeCount`).

**The proof.** On laws with finitely many values the theorem is `countAxioms_iff`; its steps on data
are used. An arbitrary law is between two such laws, one that is sooner and one that is later, whose
discounted probabilities have the same limit.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set Filter WholeCount
open scoped ENNReal Topology

/-! ### The data and the axioms -/

/-- **What a count reads of one waypoint, with any law of the time of arrival** (for review); the
counterpart of `WayDatum`. -/
@[ext] structure TimeDatum where
  /-- the weight `Ψ_h(a)` of the action; 1 if the human has no action in this move -/
  act : ℝ
  /-- the volume of the state, in units of the yardstick `p₀` -/
  vol : ℝ
  /-- the law of the time until the waypoint, on the event that it is reached if the human aims at
  it; the mass is the probability of reaching it -/
  law : Measure ℝ
  /-- the count after the waypoint -/
  later : ℝ

namespace TimeDatum

/-- **The waypoint `e`, reached through the waypoint `k`**: the products of the weights and of the
volumes, and the law of the total time (the convolution).

* `k`, `e`: the two waypoints

The result is a waypoint. -/
noncomputable def after (k e : TimeDatum) : TimeDatum where
  act := k.act * e.act
  vol := k.vol * e.vol
  law := k.law ∗ e.law
  later := e.later

/-- **One volume**: the weight of the action is made a factor of the volume.

* `e`: the waypoint

The result is a waypoint with `act = 1`. -/
def joint (e : TimeDatum) : TimeDatum := ⟨1, e.act * e.vol, e.law, e.later⟩

/-- **The data that a sound hierarchy can have.**

* `e`: the waypoint

The result is a proposition, the conjunction of the fields. -/
structure Good (e : TimeDatum) : Prop where
  /-- the weight of the action is positive -/
  act_pos : 0 < e.act
  /-- the volume is positive -/
  vol_pos : 0 < e.vol
  /-- the time of arrival has a law of a wait -/
  wait : IsTimeLaw e.law
  /-- the count after the waypoint is at least 1 -/
  one_le : 1 ≤ e.later

end TimeDatum

/-- **The count of the note as a function of the data**, `1 + ∑ v^(1−ζ) (∫ e^(−ω t) dμ(t))^ζ x`.

* `ζ`: the exponent
* `ω`: the discount rate
* `m`: the waypoints

The result is a real. -/
noncomputable def timeCount (ζ ω : ℝ) (m : Multiset TimeDatum) : ℝ :=
  1 + (m.map fun e => termReal ζ (e.act * e.vol) (laplace ω e.law) * e.later).sum

/-- **The axioms (V0) to (V6) on a function of the data, with any law of the time of arrival** (for
review). Each is the axiom of the same name in `WholeCountAxioms.lean`, asked for all good data.

* `Φ`: the function

The result is a proposition, the conjunction of the fields. -/
structure TimeCountAxioms (Φ : Multiset TimeDatum → ℝ) : Prop where
  /-- (V0) with no waypoint the count is 1 -/
  theEnd : Φ 0 = 1
  /-- (V1) of the weight of the action and the volume only the product counts -/
  sameData : ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → Φ m = Φ (m.map TimeDatum.joint)
  /-- (V2) the difference that a waypoint makes does not depend on the other waypoints -/
  separate : ∀ (e : TimeDatum) m n, e.Good → (∀ a ∈ m, a.Good) → (∀ a ∈ n, a.Good) →
    Φ (e ::ₘ m) - Φ m = Φ (e ::ₘ n) - Φ n
  /-- (V3) a goal is a path: the waypoints `m` after `k` may be listed as waypoints themselves -/
  flat : ∀ (k : TimeDatum) m n, k.Good → (∀ a ∈ m, a.Good) → (∀ a ∈ n, a.Good) → 1 ≤ Φ m →
    Φ ({ k with later := Φ m } ::ₘ n) = Φ ({ k with later := Φ 0 } ::ₘ (m.map k.after + n))
  /-- (V4) if by every time the arrival is at least as likely, the waypoint does not count less -/
  sooner : ∀ (k : TimeDatum) (μ : Measure ℝ) n, k.Good → IsTimeLaw μ → (∀ a ∈ n, a.Good) →
    (∀ t, k.law (Iic t) ≤ μ (Iic t)) → Φ (k ::ₘ n) ≤ Φ ({ k with law := μ } ::ₘ n)
  /-- (V4) some wait leaves something -/
  someWait : ∃ d p : ℝ, 0 < d ∧ 0 < p ∧ p ≤ 1 ∧ ∀ (k : TimeDatum) n, k.Good → (∀ a ∈ n, a.Good) →
    Φ ({ k with law := ENNReal.ofReal p • Measure.dirac 0 } ::ₘ n) ≤
      Φ ({ k with law := Measure.dirac d } ::ₘ n)
  /-- (V4) laws that count alike may be exchanged -/
  exchange : ∀ (k : TimeDatum) (μ ν : Measure ℝ) n, k.Good → IsTimeLaw μ →
    IsTimeLaw (k.law + ν) → IsTimeLaw (μ + ν) → (∀ a ∈ n, a.Good) →
      Φ (k ::ₘ n) = Φ ({ k with law := μ } ::ₘ n) →
        Φ ({ k with law := k.law + ν } ::ₘ n) = Φ ({ k with law := μ + ν } ::ₘ n)
  /-- (V5) a larger probability counts more -/
  likelier : ∀ (k : TimeDatum) (p p' : ℝ) n, 0 ≤ p → p < p' → p' ≤ 1 → k.Good →
    (∀ a ∈ n, a.Good) → Φ ({ k with law := ENNReal.ofReal p • Measure.dirac 0 } ::ₘ n) <
      Φ ({ k with law := ENNReal.ofReal p' • Measure.dirac 0 } ::ₘ n)
  /-- (V5) one more goal as good as staying doubles the count -/
  unit : Φ {⟨1, 1, Measure.dirac 0, Φ 0⟩} = 2 * Φ 0
  /-- (V6) a state split in two counts the same -/
  split : ∀ (k : TimeDatum) (v v' : ℝ) n, 0 < v → 0 < v' → k.Good → (∀ a ∈ n, a.Good) →
    Φ ({ k with vol := v + v' } ::ₘ n) =
      Φ ({ k with vol := v, law := ENNReal.ofReal (v / (v + v')) • k.law } ::ₘ
        { k with vol := v', law := ENNReal.ofReal (v' / (v + v')) • k.law } ::ₘ n)

/-! ### Laws with finitely many values -/

/-- **A law with finitely many values as a measure.**

* `μ`: the law, a finite combination of times

The result is the measure `∑ μ(d) δ_d`. -/
noncomputable def lawMeasure (μ : Meas ℝ ℝ) : Measure ℝ :=
  μ.sum fun d w => ENNReal.ofReal w • Measure.dirac d

/-- the measure of a point mass with a factor.

* `p`: the factor
* `d`: the time

The result is `p δ_d`. -/
theorem lawMeasure_smul_pure (p d : ℝ) :
    lawMeasure (p • Meas.pure d) = ENNReal.ofReal p • Measure.dirac d := by
  rw [lawMeasure, Meas.pure, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.sum_single_index (by rw [ENNReal.ofReal_zero, zero_smul])]

/-- the measure of a sure time.

* `d`: the time

The result is `δ_d`. -/
theorem lawMeasure_pure (d : ℝ) : lawMeasure (Meas.pure d) = Measure.dirac d := by
  have h := lawMeasure_smul_pure 1 d
  rwa [one_smul, ENNReal.ofReal_one, one_smul] at h

/-- an integral against the measure of a law.

* `μ`: the law (implicit)
* `h`: its weights are not negative
* `f`: the function

The result is `∫ f = E_μ[f]`. -/
theorem integral_lawMeasure {μ : Meas ℝ ℝ} (h : ∀ d, 0 ≤ μ d) (f : ℝ → ℝ) :
    ∫ t, f t ∂lawMeasure μ = Meas.expect μ f := by
  rw [lawMeasure, Finsupp.sum, integral_finsetSum_measure fun d _ =>
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h d), integral_dirac]

/-- the measure of a law, on a set.

* `μ`: the law
* `B`: the set (implicit)
* `hB`: it is measurable

The result is the sum of the weights in `B`. -/
theorem lawMeasure_apply (μ : Meas ℝ ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    lawMeasure μ B = μ.sum fun d w => ENNReal.ofReal w * B.indicator 1 d := by
  rw [lawMeasure, Finsupp.sum, sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]

/-- the measure of a law is finite.

* `μ`: the law -/
instance (μ : Meas ℝ ℝ) : IsFiniteMeasure (lawMeasure μ) := ⟨by
  rw [lawMeasure_apply _ MeasurableSet.univ, Finsupp.sum]
  exact ENNReal.sum_lt_top.2 fun d _ => by simp⟩

/-- two finite measures on ℝ that give the same integral to every indicator function are equal.

* `[MeasureTheory.IsFiniteMeasure m]`, `[MeasureTheory.IsFiniteMeasure m']`: the measure is finite;
  the measure is finite
* `m`, `m'`: the measures (implicit)
* `h`: that hypothesis

The result is `m = m'`. -/
theorem measure_ext_indicator {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : ∀ B : Set ℝ, MeasurableSet B →
      ∫ t, B.indicator (1 : ℝ → ℝ) t ∂m = ∫ t, B.indicator (1 : ℝ → ℝ) t ∂m') : m = m' := by
  refine Measure.ext fun B hB => ?_
  have e := h B hB
  rw [integral_indicator_one hB, integral_indicator_one hB] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

/-- an indicator function is integrable against a finite measure.

* `[MeasureTheory.IsFiniteMeasure m]`: the measure is finite
* `m`: the measure (implicit)
* `B`: the set (implicit)
* `hB`: it is measurable

The result is that integrability. -/
theorem integrable_indicator_one {m : Measure ℝ} [IsFiniteMeasure m] {B : Set ℝ}
    (hB : MeasurableSet B) : Integrable (B.indicator (1 : ℝ → ℝ)) m :=
  (integrable_const (1 : ℝ)).indicator hB

/-- the measure of a sum of two laws.

* `μ`, `ν`: the laws (implicit)
* `h`, `h'`: their weights are not negative

The result is the sum of the measures. -/
theorem lawMeasure_add {μ ν : Meas ℝ ℝ} (h : ∀ d, 0 ≤ μ d) (h' : ∀ d, 0 ≤ ν d) :
    lawMeasure (μ + ν) = lawMeasure μ + lawMeasure ν := measure_ext_indicator fun B hB => by
  rw [integral_lawMeasure (fun d => add_nonneg (h d) (h' d)),
    integral_add_measure (integrable_indicator_one hB) (integrable_indicator_one hB),
    integral_lawMeasure h, integral_lawMeasure h', Meas.expect_add]

/-- the measure of a multiple of a law.

* `μ`: the law (implicit)
* `h`: its weights are not negative
* `c`: the factor (implicit)
* `hc`: it is not negative

The result is the multiple of the measure. -/
theorem lawMeasure_smul {μ : Meas ℝ ℝ} (h : ∀ d, 0 ≤ μ d) {c : ℝ} (hc : 0 ≤ c) :
    lawMeasure (c • μ) = ENNReal.ofReal c • lawMeasure μ := by
  have : IsFiniteMeasure (ENNReal.ofReal c • lawMeasure μ) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine measure_ext_indicator fun B _ => ?_
  rw [integral_lawMeasure (fun d => mul_nonneg hc (h d)), integral_smul_measure,
    integral_lawMeasure h, Meas.expect_smul, ENNReal.toReal_ofReal hc]

/-- the measure of the law of the total of two independent waits is the convolution.

* `μ`, `ν`: the laws (implicit)
* `h`, `h'`: they are laws of waits

The result is `lawMeasure (waitConv μ ν) = lawMeasure μ ∗ lawMeasure ν`. -/
theorem lawMeasure_conv {μ ν : Meas ℝ ℝ} (h : IsWaitLaw μ) (h' : IsWaitLaw ν) :
    lawMeasure (waitConv μ ν) = lawMeasure μ ∗ lawMeasure ν := measure_ext_indicator fun B hB => by
  have p := fun {κ : Meas ℝ ℝ} (hκ : IsWaitLaw κ) => (Meas.nonNeg_iff κ).1 hκ.sub.1
  rw [integral_lawMeasure (p (isWaitLaw_conv h h')), integral_conv (integrable_indicator_one hB),
    integral_lawMeasure (p h), waitConv, Meas.expect_bind]
  refine Meas.expect_congr fun d _ => ?_
  rw [Meas.expect_map, integral_lawMeasure (p h')]

/-- the measure of a law of a wait is a law of a wait.

* `μ`: the law (implicit)
* `h`: it is one

The result is `IsTimeLaw (lawMeasure μ)`. -/
theorem isTimeLaw_lawMeasure {μ : Meas ℝ ℝ} (h : IsWaitLaw μ) : IsTimeLaw (lawMeasure μ) := by
  constructor
  · rw [lawMeasure_apply _ measurableSet_Iio]
    refine Finset.sum_eq_zero fun d hd => ?_
    have h0 : d ∉ Iio (0 : ℝ) := fun h1 => (h.nonneg d hd).not_gt h1
    simp only [indicator_of_notMem h0, mul_zero]
  · rw [lawMeasure_apply _ MeasurableSet.univ, Finsupp.sum]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => (Meas.nonNeg_iff μ).1 h.sub.1 d,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h.sub.2

/-- the discounted probability of a law with finitely many values.

* `ω`: the discount rate
* `μ`: the law (implicit)
* `h`: it is a law of a wait

The result is `laplace ω (lawMeasure μ) = E_μ[e^(−ω d)]`. -/
theorem laplace_lawMeasure (ω : ℝ) {μ : Meas ℝ ℝ} (h : IsWaitLaw μ) :
    laplace ω (lawMeasure μ) = Meas.expect μ (expFactor ω) :=
  integral_lawMeasure ((Meas.nonNeg_iff μ).1 h.sub.1) _

end SafeAgents
