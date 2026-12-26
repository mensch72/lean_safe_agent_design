import Trial.Power.RandNeededCountFam

/-!
# Trial: readings of the law of a time of arrival, for the examples

The members of the family `timeFam` read the law `μ` of the time of arrival by a function `B`
(`RandNeededCountFam.lean`). This file has the three that the examples of
`RandNeededCountRivals.lean` use:

* `laplace ω`, the discounted probability of arrival, for any rate `ω ≥ 0`; for `ω = 0` it is the
  probability of arrival;
* `atomRead`: only the chances of single points of time count, the sum of `μ({t})` over all `t`;
* `nowRead`: only what comes at once counts, `μ({0})`.

Each of them is linear in the law, and the value of a sum of two independent times is the product of
the values (`LinRead`). For the second one this is `tsum_conv`: a sum of two independent times takes
single values with positive chance only if both do.

`LinRead.cond`, `LinRead.mul_cond`: which conditions of `TimeFamCond` such a reading, or a product
of two of them, meets.

**Status**: every theorem is proved in Lean, with the standard axioms only. Definitions for the
proofs: `LinRead`, `atomRead`, `nowRead`.
-/

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal

namespace WholeCount

/-- **A reading of laws that is linear and multiplicative.**

* `B`: the reading

The result is a proposition, the conjunction of the fields. -/
structure LinRead (B : Measure ℝ → ℝ) : Prop where
  /-- it is not negative -/
  nonneg : ∀ μ, 0 ≤ B μ
  /-- the value of a sum of two independent times is the product of the values -/
  conv : ∀ μ ν, IsTimeLaw μ → IsTimeLaw ν → B (μ ∗ ν) = B μ * B ν
  /-- two ways that exclude each other add up -/
  add : ∀ μ ν, IsTimeLaw μ → IsTimeLaw ν → B (μ + ν) = B μ + B ν
  /-- a chance is a factor -/
  smul : ∀ (r : ℝ) μ, 0 ≤ r → B (ENNReal.ofReal r • μ) = r * B μ
  /-- to be there at once for sure is read as 1 -/
  now : B (Measure.dirac 0) = 1

/-! ### Which conditions they meet -/

/-- **A linear reading, alone.** With `f = g = id` and without volumes it meets the condition of
every axiom that does not compare waits.

* `h`, `ha`, `ha'`: `WholeCount.LinRead B`; `a ≠ WholeCount.TimeCountClause.sooner`; `a ≠
  WholeCount.TimeCountClause.someWait`
* `B`: the reading (implicit), with `h`: it is linear and multiplicative
* `a`: the axiom (implicit), with `ha`, `ha'`: it is not one of the two that compare waits

The result is `TimeFamCond` for `a`. -/
theorem LinRead.cond {B : Measure ℝ → ℝ} (h : LinRead B) {a : TimeCountClause}
    (ha : a ≠ .sooner) (ha' : a ≠ .someWait) : TimeFamCond id id 0 0 B a := by
  cases a with
  | theEnd => exact rfl
  | sameData => exact rfl
  | separate => exact ⟨0, fun y => (add_zero y).symm⟩
  | flat => exact ⟨fun y _ => (add_sub_cancel (1 : ℝ) y).symm, h.conv⟩
  | sooner => exact absurd rfl ha
  | someWait => exact absurd rfl ha'
  | exchange =>
    intro μ μ' ν h1 h2 h3 _ e
    have h4 : IsTimeLaw ν := h3.mono (Measure.le_add_left le_rfl)
    rw [h.add μ ν h1 h4, h.add μ' ν h2 h4, e]
  | unit => exact ⟨h.now, by show (1 : ℝ) + 1 = 2 * 1; norm_num⟩
  | split =>
    intro μ r _ hr _
    rw [h.smul r μ hr.le, sub_zero, Real.rpow_one]

/-- **A product of two linear readings**, with the exponent `−1` of the volume of the state, meets
the condition of every axiom but four.

* `h₁`, `h₂`, `h1`, `h2`: `WholeCount.LinRead B₁`; `WholeCount.LinRead B₂`; `a ≠
  WholeCount.TimeCountClause.sooner`; `a ≠ WholeCount.TimeCountClause.someWait`
* `h3`, `h4`: `a ≠ WholeCount.TimeCountClause.exchange`; `a ≠ WholeCount.TimeCountClause.sameData`
* `B₁`, `B₂`: the two readings (implicit), with `h₁`, `h₂`: they are linear and multiplicative
* `β`: the exponent of the weight of the action
* `a`: the axiom (implicit), with `h1`, `h2`, `h3`, `h4`: it is none of the four

The result is `TimeFamCond` for `a`. -/
theorem LinRead.mul_cond {B₁ B₂ : Measure ℝ → ℝ} (h₁ : LinRead B₁) (h₂ : LinRead B₂) (β : ℝ)
    {a : TimeCountClause} (h1 : a ≠ .sooner) (h2 : a ≠ .someWait) (h3 : a ≠ .exchange)
    (h4 : a ≠ .sameData) : TimeFamCond id id β (-1) (fun μ => B₁ μ * B₂ μ) a := by
  cases a with
  | theEnd => exact rfl
  | sameData => exact absurd rfl h4
  | separate => exact ⟨0, fun y => (add_zero y).symm⟩
  | flat =>
    refine ⟨fun y _ => (add_sub_cancel (1 : ℝ) y).symm, fun μ ν hμ hν => ?_⟩
    show B₁ (μ ∗ ν) * B₂ (μ ∗ ν) = B₁ μ * B₂ μ * (B₁ ν * B₂ ν)
    rw [h₁.conv μ ν hμ hν, h₂.conv μ ν hμ hν]
    ring
  | sooner => exact absurd rfl h1
  | someWait => exact absurd rfl h2
  | exchange => exact absurd rfl h3
  | unit =>
    refine ⟨?_, by show (1 : ℝ) + 1 = 2 * 1; norm_num⟩
    show B₁ (Measure.dirac 0) * B₂ (Measure.dirac 0) = 1
    rw [h₁.now, h₂.now, one_mul]
  | split =>
    intro μ r _ hr _
    show B₁ (ENNReal.ofReal r • μ) * B₂ (ENNReal.ofReal r • μ) =
      r ^ (1 - (-1 : ℝ)) * (B₁ μ * B₂ μ)
    rw [h₁.smul r μ hr.le, h₂.smul r μ hr.le, show 1 - (-1 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    ring

/-- how a chance to be there at once is read.

* `h`, `hc`: `WholeCount.LinRead B`; `0 ≤ c`
* `B`: the reading (implicit), with `h`: it is linear and multiplicative
* `c`: the chance (implicit), with `hc`: it is not negative

The result is `B(c δ₀) = c`. -/
theorem LinRead.gate {B : Measure ℝ → ℝ} (h : LinRead B) {c : ℝ} (hc : 0 ≤ c) :
    B (ENNReal.ofReal c • Measure.dirac 0) = c := by rw [h.smul c _ hc, h.now, mul_one]

/-- a linear reading takes a chance with the exponent 1.

* `h`, `hc`: `WholeCount.LinRead B`; `0 < c`
* `B`: the reading (implicit), with `h`: it is linear and multiplicative
* `c`: the chance, with `hc`: it is positive; the last argument: it is at most 1

The result is `B(c δ₀) = c^1`. -/
theorem LinRead.gate_one {B : Measure ℝ → ℝ} (h : LinRead B) (c : ℝ) (hc : 0 < c) (_ : c ≤ 1) :
    B (ENNReal.ofReal c • Measure.dirac 0) = c ^ (1 : ℝ) := by rw [h.gate hc.le, Real.rpow_one]

/-- a product of two linear readings takes a chance with the exponent 2.

* `h₁`, `h₂`, `hc`: `WholeCount.LinRead B₁`; `WholeCount.LinRead B₂`; `0 < c`
* `B₁`, `B₂`: the readings (implicit), with `h₁`, `h₂`: they are linear and multiplicative
* `c`: the chance, with `hc`: it is positive; the last argument: it is at most 1

The result is `B₁(c δ₀) B₂(c δ₀) = c^2`. -/
theorem LinRead.gate_two {B₁ B₂ : Measure ℝ → ℝ} (h₁ : LinRead B₁) (h₂ : LinRead B₂) (c : ℝ)
    (hc : 0 < c) (_ : c ≤ 1) : B₁ (ENNReal.ofReal c • Measure.dirac 0) *
      B₂ (ENNReal.ofReal c • Measure.dirac 0) = c ^ (2 : ℝ) := by
  rw [h₁.gate hc.le, h₂.gate hc.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]

/-! ### The discounted probability -/

/-- **The discounted probability of arrival is linear and multiplicative.**

* `hω`: `0 ≤ ω`
* `ω`: the rate (implicit), with `hω`: it is not negative

The result is `LinRead (laplace ω)`. -/
theorem linRead_laplace {ω : ℝ} (hω : 0 ≤ ω) : LinRead (laplace ω) where
  nonneg _ := integral_nonneg fun _ => (Real.exp_pos _).le
  conv μ ν hμ hν := by
    have := hμ.finite
    have := hν.finite
    exact laplace_conv ω μ ν
  add _ _ hμ hν := laplace_add hω hμ hν
  smul r μ hr := by rw [laplace_smul, ENNReal.toReal_ofReal hr]
  now := by rw [laplace_dirac, expFactor_zero]

/-- the probability of arrival meets the two conditions that compare waits, and so does the
discounted probability for every rate `ω ≥ 0`.

* `hω`: `0 ≤ ω`
* `ω`: the rate (implicit), with `hω`: it is not negative

The result is the conjunction of the two. -/
theorem laplace_waits {ω : ℝ} (hω : 0 ≤ ω) :
    TimeFamCond id id 0 0 (laplace ω) .sooner ∧ TimeFamCond id id 0 0 (laplace ω) .someWait := by
  refine ⟨fun μ ν hμ hν h => laplace_mono hω hμ hν h, 1, expFactor ω 1, one_pos, Real.exp_pos _,
    expFactor_le_one hω zero_le_one, ?_⟩
  rw [(linRead_laplace hω).gate (c := expFactor ω 1) (Real.exp_pos _).le, laplace_dirac]

/-! ### Single points of time -/

/-- **The chance that a sum of two independent times is `t`** is the sum of the chances of the pairs
of single values that add up to `t`.

* `[MeasureTheory.SFinite ν]`: the measure is a sum of finite ones
* `μ`, `ν`: the two laws
* `t`: the time

The result is `(μ ∗ ν){t} = ∑ₛ ν{t − s} μ{s}`. -/
theorem conv_singleton (μ ν : Measure ℝ) [SFinite ν] (t : ℝ) :
    (μ ∗ ν) {t} = ∑' s : ℝ, ν {t - s} * μ {s} := by
  have h1 : (μ ∗ ν) {t} = ∫⁻ s, ν {t - s} ∂μ := by
    rw [← lintegral_indicator_one (measurableSet_singleton t),
      Measure.lintegral_conv (measurable_one.indicator (measurableSet_singleton t))]
    refine lintegral_congr fun s => ?_
    rw [← lintegral_indicator_one (measurableSet_singleton (t - s))]
    refine lintegral_congr fun r => ?_
    simp only [indicator, mem_singleton_iff, eq_sub_iff_add_eq', Pi.one_apply]
  have hC : {s : ℝ | 0 < ν {t - s}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun s => measurableSet_singleton (t - s))
      fun a b hab => disjoint_singleton.2 fun e => hab (sub_right_injective e)
  have hs : Function.support (fun s => ν {t - s}) ⊆ {s : ℝ | 0 < ν {t - s}} := fun s hs =>
    pos_iff_ne_zero.2 hs
  rw [h1, ← indicator_eq_self.2 hs, lintegral_indicator hC.measurableSet, lintegral_countable _ hC]
  exact tsum_subtype_eq_of_support_subset (f := fun s => ν {t - s} * μ {s}) fun s h =>
    hs (left_ne_zero_of_mul h)

/-- **The chances of single points of time multiply** for a sum of two independent times.

* `[MeasureTheory.SFinite ν]`: the measure is a sum of finite ones
* `μ`, `ν`: the two laws

The result is `∑ (μ ∗ ν){t} = ∑ μ{t} · ∑ ν{t}`. -/
theorem tsum_conv (μ ν : Measure ℝ) [SFinite ν] :
    ∑' t : ℝ, (μ ∗ ν) {t} = (∑' t : ℝ, μ {t}) * ∑' t : ℝ, ν {t} := by
  calc ∑' t : ℝ, (μ ∗ ν) {t} = ∑' (t : ℝ) (s : ℝ), ν {t - s} * μ {s} :=
        tsum_congr fun t => conv_singleton μ ν t
    _ = ∑' (s : ℝ) (t : ℝ), ν {t - s} * μ {s} := tsum_comm
    _ = ∑' s : ℝ, (∑' t : ℝ, ν {t}) * μ {s} := tsum_congr fun s => by
        rw [ENNReal.tsum_mul_right]
        exact congrArg (· * μ {s}) ((Equiv.subRight s).tsum_eq fun t => ν {t})
    _ = _ := by rw [ENNReal.tsum_mul_left, mul_comm]

/-- the chances of single points of time add up to at most the mass.

* `μ`: the law

The result is `∑ μ{t} ≤ μ(ℝ)`. -/
theorem tsum_singleton_le (μ : Measure ℝ) : ∑' t : ℝ, μ {t} ≤ μ univ := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s => (sum_measure_singleton (μ := μ)).trans_le (measure_mono (subset_univ _))

/-- **Only the chances of single points of time count**: the reading of the example for the axiom
that an earlier arrival does not count less.

* `μ`: the law of the time of arrival

The result is the sum of `μ({t})` over all times `t`. -/
noncomputable def atomRead (μ : Measure ℝ) : ℝ := (∑' t : ℝ, μ {t}).toReal

/-- a sure time is a single point.

* `d`: the time

The result is `atomRead δ_d = 1`. -/
theorem atomRead_dirac (d : ℝ) : atomRead (Measure.dirac d) = 1 := by
  rw [atomRead, tsum_eq_single d fun t ht => ?_]
  · simp
  · rw [Measure.dirac_apply' _ (measurableSet_singleton t)]
    exact indicator_of_notMem (fun h => ht (mem_singleton_iff.1 h).symm) _

/-- a law without single values of positive chance does not count.

* `h`: `∀ (t : ℝ), μ {t} = 0`
* `μ`: the law (implicit), with `h`: no single time has a positive chance

The result is `atomRead μ = 0`. -/
theorem atomRead_noAtoms {μ : Measure ℝ} (h : ∀ t, μ {t} = 0) : atomRead μ = 0 := by
  simp [atomRead, h]

/-- **It is linear and multiplicative.** The result is `LinRead atomRead`. -/
theorem linRead_atomRead : LinRead atomRead where
  nonneg _ := ENNReal.toReal_nonneg
  conv μ ν hμ hν := by
    have := hν.finite
    rw [atomRead, tsum_conv, ENNReal.toReal_mul]
    rfl
  add μ ν hμ hν := by
    have fin : ∀ κ : Measure ℝ, IsTimeLaw κ → ∑' t : ℝ, κ {t} ≠ ∞ := fun κ h =>
      ((tsum_singleton_le κ).trans_lt (h.le_one.trans_lt ENNReal.one_lt_top)).ne
    rw [atomRead, atomRead, atomRead, ← ENNReal.toReal_add (fin μ hμ) (fin ν hν),
      ← tsum_add]
    rfl
  smul r μ hr := by
    have e : ∑' t : ℝ, (ENNReal.ofReal r • μ) {t} = ENNReal.ofReal r * ∑' t : ℝ, μ {t} := by
      rw [← ENNReal.tsum_mul_left]
      rfl
    rw [atomRead, e, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
    rfl
  now := atomRead_dirac 0

/-! ### What comes at once -/

/-- **Only what comes at once counts**: the reading of the example for the axiom that some wait
leaves something.

* `μ`: the law of the time of arrival

The result is `μ({0})`. -/
noncomputable def nowRead (μ : Measure ℝ) : ℝ := (μ {0}).toReal

/-- a law of a wait has no mass at a negative time.

* `h`, `ht`: `IsTimeLaw μ`; `t < 0`
* `μ`: the law (implicit), with `h`: it is one
* `t`: the time (implicit), with `ht`: it is negative

The result is `μ{t} = 0`. -/
theorem singleton_of_neg {μ : Measure ℝ} (h : IsTimeLaw μ) {t : ℝ} (ht : t < 0) : μ {t} = 0 :=
  measure_mono_null (singleton_subset_iff.2 ht) h.nonneg

/-- **It is linear and multiplicative.** The result is `LinRead nowRead`. -/
theorem linRead_nowRead : LinRead nowRead where
  nonneg _ := ENNReal.toReal_nonneg
  conv μ ν hμ hν := by
    have := hν.finite
    have e : (μ ∗ ν) {0} = ν {0} * μ {0} := by
      rw [conv_singleton, tsum_eq_single (0 : ℝ) fun s hs => ?_, sub_zero]
      rcases lt_or_gt_of_ne hs with h | h
      · rw [singleton_of_neg hμ h, mul_zero]
      · rw [singleton_of_neg hν (by linarith : 0 - s < 0), zero_mul]
    rw [nowRead, e, ENNReal.toReal_mul, mul_comm]
    rfl
  add μ ν hμ hν := by
    have := hμ.finite
    have := hν.finite
    exact ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _)
  smul r μ hr := by
    show (ENNReal.ofReal r * μ {0}).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
    rfl
  now := by simp [nowRead]

end WholeCount

end SafeAgents
