import Trial.Power.RandNeededCountRivals
import Trial.Power.RandNeededSteady

/-!
# Trial: which examples for sure waits do not carry over to waits with any law

For sure waits each axiom on the count has an example that meets all the others
(`WholeCountExcept.lean`, `WholeMetricRival.lean`). Most of them carry over to random times
(`RandNeededCountRivals.lean`). Two do not:

* **A negative discount rate** (`longer`: a longer wait counts more). Suppose a reading of the laws
  is linear, and the value of a sum of two independent times is the product of the values, for all
  laws. Then a longer sure wait never counts more (`LinRead.longer`). The reason: if one hour
  counted with a factor above 1, a random time with a heavy tail would have no finite value. So this
  part of (V4) comes for free with such readings; the part that is left compares random times with
  other laws, and needs another example (`timeExcept_sooner`).
* **A negative exponent** (`likelier`: a smaller chance counts more). It breaks the axiom that an
  earlier arrival does not count less (`timeCount_neg_not_sooner`), which compares laws of different
  masses too. No example can take its place: the axiom follows from the others (`likelier_of_rest`).
  This depends on two of them. If an earlier arrival is asked not to count less only where the
  probability of arrival is the same, the old example is one again (`likelier_needed_sameMass`).
  Without the axiom that halving a chance costs one bit, a count in which chance plays no role is
  one (`likelier_needed_alone`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set WholeLow WholeMetric
open scoped ENNReal

namespace WholeCount

variable {B : Measure ℝ → ℝ}

/-- a linear reading is monotone in the law.

* `h`, `hν`, `hle`: `WholeCount.LinRead B`; `IsTimeLaw ν`; `μ ≤ ν`
* `B`: the reading (implicit), with `h`: it is linear and multiplicative
* `μ`, `ν`: two laws (implicit), with `hν`: the second is a law of a wait, `hle`: `μ ≤ ν`

The result is `B μ ≤ B ν`. -/
theorem LinRead.mono (h : LinRead B) {μ ν : Measure ℝ} (hν : IsTimeLaw ν) (hle : μ ≤ ν) :
    B μ ≤ B ν := by
  have hμ := hν.mono hle
  have := hμ.finite
  have e := h.add (ν - μ) μ (hν.mono Measure.sub_le) hμ
  rw [Measure.sub_add_cancel_of_le hle] at e
  linarith [h.nonneg (ν - μ)]

/-- the value of `n` equal sure waits, one after the other.

* `h`, `hd`: `WholeCount.LinRead B`; `0 ≤ d`
* `B`: the reading (implicit), with `h`: it is linear and multiplicative
* `d`: the wait (implicit), with `hd`: it is not negative
* `n`: how many

The result is `B(δ_{n d}) = B(δ_d)^n`. -/
theorem LinRead.dirac_mul (h : LinRead B) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    B (Measure.dirac (n * d)) = B (Measure.dirac d) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, h.now, pow_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, ← h.conv _ _ (isTimeLaw_dirac (by positivity)) (isTimeLaw_dirac hd),
      Measure.dirac_conv_dirac, Nat.cast_succ, add_one_mul]

/-- **A sure wait never counts more than no wait**, for a reading that is linear and multiplicative
on all laws.

* `h`, `hd`: `WholeCount.LinRead B`; `0 ≤ d`
* `B`: the reading (implicit), with `h`: it is linear and multiplicative
* `d`: the wait (implicit), with `hd`: it is not negative

The result is `B(δ_d) ≤ 1`. -/
theorem LinRead.dirac_le_one (h : LinRead B) {d : ℝ} (hd : 0 ≤ d) : B (Measure.dirac d) ≤ 1 := by
  by_contra hb
  obtain ⟨ε, hε, e⟩ : ∃ ε : ℝ, 0 < ε ∧ B (Measure.dirac d) = 1 + ε :=
    ⟨B (Measure.dirac d) - 1, sub_pos.2 (not_le.1 hb), by ring⟩
  -- a random time that is `4^k d` with the probability `2^(−(k+1))`
  obtain ⟨T, hT⟩ := exists_heavy
  have hm : Measurable fun t : ℝ => t * d := by fun_prop
  have hν : IsTimeLaw (T.law.map fun t => t * d) := by
    constructor
    · rw [Measure.map_apply hm measurableSet_Iio]
      refine measure_mono_null (fun t ht => ?_) T.nonneg
      exact not_le.1 fun h0 => absurd (mem_Iio.1 ht) (not_lt.2 (mul_nonneg h0 hd))
    · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, T.mass]
  have key : ∀ k : ℕ, 2 ^ k * (ε / 2) ≤ B (T.law.map fun t => t * d) := fun k => by
    have h1 := Measure.map_mono (hT k) hm
    rw [RandTime.law_sure (by positivity), Measure.map_smul _ hm.aemeasurable,
      Measure.map_dirac' hm] at h1
    have h2 := h.mono hν h1
    have h3 : B (Measure.dirac ((4 : ℝ) ^ k * d)) = (1 + ε) ^ 4 ^ k := by
      have := h.dirac_mul hd (4 ^ k)
      rwa [Nat.cast_pow, Nat.cast_ofNat, e] at this
    rw [h.smul _ _ (by positivity), h3] at h2
    have h4 : 1 + ((4 ^ k : ℕ) : ℝ) * ε ≤ (1 + ε) ^ 4 ^ k :=
      one_add_mul_le_pow (by linarith) _
    rw [Nat.cast_pow, Nat.cast_ofNat] at h4
    have h5 : (1 / 2 : ℝ) ^ (k + 1) * (4 ^ k * ε) = 2 ^ k * (ε / 2) := by
      rw [pow_succ, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
      have h6 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination (2 ^ k * ε / 2) * h6
    refine le_trans ?_ h2
    rw [← h5]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B (T.law.map fun t => t * d) / (ε / 2)) one_lt_two
  rw [div_lt_iff₀ (half_pos hε)] at hk
  exact absurd (key k) (not_le.2 hk)

/-- **A longer sure wait never counts more**, for a reading that is linear and multiplicative on all
laws. So the example with a negative discount rate has no counterpart for random times.

* `h`, `hp`, `hd`, `hdd`: `WholeCount.LinRead B`; `0 ≤ p`; `0 ≤ d`; `d ≤ d'`
* `B`: the reading (implicit), with `h`: it is linear and multiplicative
* `p`: the chance (implicit), with `hp`: it is not negative
* `d`, `d'`: the waits (implicit), with `hd`: `0 ≤ d`, `hdd`: `d ≤ d'`

The result is `B(p δ_{d'}) ≤ B(p δ_d)`. -/
theorem LinRead.longer (h : LinRead B) {p d d' : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hdd : d ≤ d') :
    B (ENNReal.ofReal p • Measure.dirac d') ≤ B (ENNReal.ofReal p • Measure.dirac d) := by
  have h0 : 0 ≤ d' - d := sub_nonneg.2 hdd
  rw [h.smul p _ hp, h.smul p _ hp, ← add_sub_cancel d d', ← Measure.dirac_conv_dirac,
    h.conv _ _ (isTimeLaw_dirac hd) (isTimeLaw_dirac h0)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h.nonneg _) (h.dirac_le_one h0)) hp

/-- **A negative exponent breaks the axiom that an earlier arrival does not count less.** With
`ζ < 0` half a chance to be there at once counts more than certainty.

* `hζ`: `ζ < 0`
* `ζ`, `ω`: the exponent and the discount rate, with `hζ`: `ζ < 0`

The result is that `timeCount ζ ω` does not meet `sooner`. -/
theorem timeCount_neg_not_sooner {ζ : ℝ} (hζ : ζ < 0) (ω : ℝ) :
    ¬ TimeCountClause.sooner.Holds (timeCount ζ ω) := fun h => by
  have h1 := h ⟨1, 1, ENNReal.ofReal (1 / 2) • Measure.dirac 0, 1⟩ (Measure.dirac 0) 0
    ⟨one_pos, one_pos, isTimeLaw_now (by norm_num), le_rfl⟩ (isTimeLaw_dirac le_rfl)
    (fun e he => absurd he (Multiset.notMem_zero e)) fun t => by
      show (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) (Iic t) ≤ _
      rw [_root_.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (by norm_num))
  have e1 := timeCount_gate ζ ω (show (0 : ℝ) ≤ 1 / 2 by norm_num) 1
  have e2 := timeCount_gate ζ ω zero_le_one 1
  rw [ENNReal.ofReal_one, one_smul, Real.one_rpow] at e2
  have h2 : (1 / 2 : ℝ) ^ ζ * 1 + 1 ≤ 1 * 1 + 1 := (e1.symm.trans_le h1).trans_eq e2
  have h3 := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num) hζ
  linarith

/-- without a discount only the probability of arrival counts.

* `μ`: the law

The result is `laplace 0 μ = μ(ℝ)`. -/
theorem laplace_zero (μ : Measure ℝ) : laplace 0 μ = (μ univ).toReal := by
  rw [laplace, show expFactor 0 = fun _ => (1 : ℝ) from funext fun t => by simp [expFactor],
    integral_const, smul_eq_mul, mul_one]
  rfl

/-- **That a larger chance counts more depends on the wording of "longer wait".** Suppose an earlier
arrival is asked not to count less only if the probability of arrival is the same. Then the example
for sure waits is one again: `V = 1 + ∑ (u v)² q^(−1) V(s′)`, with the weight `u` of the action, the
volume `v` and the probability `q` of arrival, and the power `−log₂ V` of one player.

The result is a count and a power that meet the eight other axioms on the count that are left, the
weaker axiom on earlier arrivals and both axioms on the power, while half a chance to be there at
once counts more than certainty. -/
theorem likelier_needed_sameMass :
    ∃ (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ),
      (∀ a : TimeCountClause, a ≠ .sooner → a.Holds Φ) ∧
      (∀ (k : TimeDatum) (ν : Measure ℝ) (n : Multiset TimeDatum), k.Good → IsTimeLaw ν →
        (∀ a ∈ n, a.Good) → k.law univ = ν univ → (∀ t, k.law (Iic t) ≤ ν (Iic t)) →
          Φ (k ::ₘ n) ≤ Φ ({ k with law := ν } ::ₘ n)) ∧
      PowerAxioms Φ f ∧
      Φ {⟨1, 1, Measure.dirac 0, 1⟩} <
        Φ {⟨1, 1, ENNReal.ofReal (1 / 2) • Measure.dirac 0, 1⟩} := by
  have hB := linRead_laplace (le_refl (0 : ℝ))
  have base : TimeFamBase id id fun μ => (laplace 0 μ)⁻¹ :=
    timeFamBase_id fun μ _ => inv_nonneg.2 (hB.nonneg μ)
  refine ⟨timeFam id id 2 2 fun μ => (laplace 0 μ)⁻¹, famPower id id (-1),
    fun a ha => timeFam_holds base a ?_, fun k ν n _ _ _ e _ => ?_,
    timeFam_power base (by norm_num) fun c hc _ => by rw [hB.gate hc.le, Real.rpow_neg_one], ?_⟩
  · cases a with
    | theEnd => exact rfl
    | sameData => exact rfl
    | separate => exact ⟨0, fun y => (add_zero y).symm⟩
    | flat =>
      refine ⟨fun y _ => (add_sub_cancel (1 : ℝ) y).symm, fun μ ν h1 h2 => ?_⟩
      show (laplace 0 (μ ∗ ν))⁻¹ = (laplace 0 μ)⁻¹ * (laplace 0 ν)⁻¹
      rw [hB.conv _ _ h1 h2, mul_inv]
    | sooner => exact absurd rfl ha
    | someWait =>
      refine ⟨1, 1, one_pos, one_pos, le_rfl, ?_⟩
      show (laplace 0 (ENNReal.ofReal 1 • Measure.dirac 0))⁻¹ ≤ (laplace 0 (Measure.dirac 1))⁻¹
      rw [hB.gate zero_le_one, laplace_dirac, expFactor, zero_mul, neg_zero, Real.exp_zero]
    | exchange =>
      intro μ μ' ν h1 h2 h3 _ e
      have h4 : IsTimeLaw ν := h3.mono (Measure.le_add_left le_rfl)
      show (laplace 0 (μ + ν))⁻¹ = (laplace 0 (μ' + ν))⁻¹
      rw [hB.add μ ν h1 h4, hB.add μ' ν h2 h4, inv_injective e]
    | unit =>
      refine ⟨?_, by show (1 : ℝ) + 1 = 2 * 1; norm_num⟩
      show (laplace 0 (Measure.dirac 0))⁻¹ = 1
      rw [hB.now, inv_one]
    | split =>
      intro μ r _ hr _
      show (laplace 0 (ENNReal.ofReal r • μ))⁻¹ = r ^ ((1 : ℝ) - 2) * (laplace 0 μ)⁻¹
      rw [hB.smul r μ hr.le, mul_inv, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  · refine le_of_eq ?_
    rw [timeFam_cons, timeFam_cons]
    show id (1 + (_ * (laplace 0 k.law)⁻¹ * _ + _)) = id (1 + (_ * (laplace 0 ν)⁻¹ * _ + _))
    rw [laplace_zero, laplace_zero, e]
  · simp only [timeFam, Multiset.map_singleton, Multiset.sum_singleton, hB.now, Real.one_rpow, id,
      hB.gate (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num

/-- **Without the axiom on bits (V5) does not follow**: the count `V = 1 + ∑ u v V(s′)`, with the
weight `u` of the action and the volume `v`, in which chance and time play no role, meets the nine
other axioms on the count.

The result is such a count, for which half a chance to be there at once counts like certainty. -/
theorem likelier_needed_alone :
    ∃ Φ : Multiset TimeDatum → ℝ, (∀ a : TimeCountClause, a.Holds Φ) ∧
      Φ {⟨1, 1, ENNReal.ofReal (1 / 2) • Measure.dirac 0, 1⟩} = Φ {⟨1, 1, Measure.dirac 0, 1⟩} := by
  refine ⟨timeFam id id 1 1 fun _ => 1, fun a =>
    timeFam_holds (timeFamBase_id fun _ _ => zero_le_one) a ?_, by simp [timeFam]⟩
  cases a with
  | theEnd => exact rfl
  | sameData => exact rfl
  | separate => exact ⟨0, fun y => (add_zero y).symm⟩
  | flat => exact ⟨fun y _ => (add_sub_cancel (1 : ℝ) y).symm, fun _ _ _ _ => (mul_one 1).symm⟩
  | sooner => exact fun _ _ _ _ _ => le_rfl
  | someWait => exact ⟨1, 1, one_pos, one_pos, le_rfl, le_rfl⟩
  | exchange => exact fun _ _ _ _ _ _ _ _ => rfl
  | unit => exact ⟨rfl, by show (1 : ℝ) + 1 = 2 * 1; norm_num⟩
  | split =>
    intro μ r _ _ _
    show (1 : ℝ) = r ^ ((1 : ℝ) - 1) * 1
    rw [sub_self, Real.rpow_zero, mul_one]

end WholeCount

end SafeAgents
