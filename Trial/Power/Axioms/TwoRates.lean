import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Two rates: the sums of a mere wait

First Lean part of `notes/two-rates.md` (30 December 2026). On a mere wait nobody chooses for
`K` stays of the length `d`, with `a = e^(−ζ ω_H d)` the factor by which what lies ahead counts
less in the count `V` of a person and `g = e^(−ω_r d)` the factor by which later moments count
less in `V_L`.

* `geomSum r K = ∑_{j < K} r^j`, `waitWeight a g K = ∑_{t ≤ K} g^t a^(K − t)`.
* **`waitWeight_eq_geom`**: `waitWeight a g K = g^K * geomSum (a/g) (K+1)` for `g ≠ 0`.
* **`geomSum_le_inv`**: for `0 ≤ r < 1`, `geomSum r K ≤ 1 / (1 − r)`.
* **`waitWeight_R_tendsto_zero`**: for `0 ≤ g ≤ a` and `0 < R` with `a R < 1`,
  `R^K * waitWeight a g K` tends to 0.
* **`waitWeight_R_gt_one`**: for `0 < a < g` and `K ≥ 1`, at `R = 1/g`
  the product is greater than 1.
* **`waitCount_sub`**: the wait count satisfies `waitCount a g (K+1) − waitCount a g K = a^K (g − a)`.
* **`promiseSum_bounds`**: bounds for the loss sum `promiseSum κ g θ Vx Vy K` of a promise
  whose excess `Vy j − Vx j` is `g^j Δ`; **`promiseSum_bounded_iff`** and
  **`promiseSum_tendsto_atTop_of_ge`** give the criterion `a < g` against `g ≤ a`.
* **`gammaH_rpow_lt_gammaR_iff`**, **`gammaR_le_gammaH_rpow_iff`**: the thresholds
  `γ_H^ζ < γ_R` and `γ_R ≤ γ_H^ζ` in terms of `ω_r` and `ζ ω_H`.
* **`waitB_iff`**, **`waitB_exp_iff`**, **`waitB_sum_gamma_iff`**: the Axiom B sum condition
  is equivalent to `g ≤ a`, that is `ω_r ≤ ζ ω_H`.
* **`promiseSum_at_eq_bounds`**: at `a = g` the loss sum is bounded above and below by
  multiples of `K`.
* **`waitB_restricted_iff`**, **`waitB_restricted_exp_iff`**: if only rates `R ≤ Rmax`
  (or `Rmax = e^(rbar d)`) are asked, Axiom B holds exactly if `g ≤ a` or `Rmax < 1/g`
  (that is `rbar < ω_r` or `ζ ω_H ≤ ω_r`).
* **`choices_course_A_iff`**: with `m` choices at each stay the factor is `m a`, and
  `m a < g` exactly if `ω_r + ln m / d < ζ ω_H`.
* **`waitB_growth_exp_iff`**: with other options that grow at rate `β` the discount of the loss
  is `e^(−(ω_r + (1 + η/ζ)β) d)`, and Axiom B holds exactly if `ζ ω_H ≤ ω_r + (1 + η/ζ) β`.
* **`waitA_and_waitB_growth_iff`**: A and B together hold exactly for
  `ω_r < ζ ω_H ≤ ω_r + (1 + η/ζ) β`.
* **`waitA_and_waitB_restricted_iff`**: with assets of growth at most `e^(r̄ d)`, A and B
  together hold exactly for `r̄ < ω_r < ζ ω_H`.
* **`waitB_fails_witness`**: if `a < g`, the growth rate `R = 1/g` has `a R < 1` and
  `R^K w(K) > 1` for all `K ≥ 1`, so Axiom B fails.
* **`bits_held_iff`**: Axiom C(β) in numbers: `(1/ζ) log₂ (1 + (ζ + η) ω_H / ω_r) ≤ β` exactly
  if `ω_H / ω_r ≤ (2^(ζβ) − 1)/(ζ + η)`.
* **`range_nonempty_iff`**: A and C(β) leave a range exactly if `β > (1/ζ) log₂ (2 + η/ζ)`.
* **`bits_held_margin`**, **`bits_held_margin_doubling`**: with `ζ ω_H = ω_r + 1/τ` the bits
  held are `(1/ζ) log₂ (1 + (1 + η/ζ)(1 + 1/(ω_r τ)))`, and each doubling of the horizon costs
  less than `1/ζ` bits.
* **`waitB_rate_breaks`**: the growth rates that break Axiom B fill the interval
  `ω_r ≤ r < ζ ω_H`: at `R = e^(r d)` one has `a R < 1` and `R^K w(K) > 1` for every `K ≥ 1`.
* **`theoremC_T0_pos`**, **`bits_held_pos`**: for positive rates the ban `T₀` and the bits held
  back in Theorem C are positive.
* **`geomSum_tendsto_inv`**, **`rounds_share`**, **`rounds_share_gamma`**: `geomSum r K → 1/(1 − r)`
  for `0 ≤ r < 1`; with use of the share `1 − k` every round the count over `K` rounds tends to
  the share `(1 − k)/(1 − γ_h^ζ k)` of what is left (Theorem C in rounds), in particular with
  `k = γ_r^(ζ/(ζ + η))`.
* **`delay_cost_bits`**: if a stay carries the factor `e^(−ζ ω_H d)` and `b` independent bits
  multiply the count by `2^b`, a delay of one stay costs `ζ ω_H d / ln 2` bits.
* **`example_two_two_one`**: the example of Section 7 (`ζ = η = 2`, `β = 1`): the bits held are
  at most `1` exactly if `ω_H/ω_r ≤ 3/4`, and a ratio with `1/2 < ω_H/ω_r` exists.
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter

/-- the finite geometric sum `∑_{j < K} r^j`. -/
noncomputable def geomSum (r : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, r ^ j

/-- the sum of the say of the `K + 1` moments of a mere wait:
`∑_{t=0}^K g^t a^(K − t)`. -/
noncomputable def waitWeight (a g : ℝ) (K : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (K + 1), g ^ t * a ^ (K - t)

theorem geomSum_zero (r : ℝ) : geomSum r 0 = 0 := by
  simp [geomSum]

theorem geomSum_succ (r : ℝ) (K : ℕ) :
    geomSum r (K + 1) = geomSum r K + r ^ K := by
  simp [geomSum, Finset.sum_range_succ]

theorem geomSum_mul_one_sub (r : ℝ) (K : ℕ) :
    (1 - r) * geomSum r K = 1 - r ^ K := by
  induction K with
  | zero => simp [geomSum]
  | succ K ih =>
    rw [geomSum_succ, mul_add, ih, pow_succ]
    ring

theorem geomSum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    geomSum r K ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := sub_pos.2 hr1
  rw [le_div_iff₀ hpos]
  have h := geomSum_mul_one_sub r K
  have hpow : 0 ≤ r ^ K := pow_nonneg hr0 K
  nlinarith

theorem geomSum_ge_nat {r : ℝ} (hr : 1 ≤ r) (K : ℕ) :
    (K : ℝ) ≤ geomSum r K := by
  induction K with
  | zero => simp [geomSum]
  | succ K ih =>
    rw [geomSum_succ]
    have hpow : 1 ≤ r ^ K := one_le_pow₀ hr
    push_cast
    linarith

theorem geomSum_succ_eq (r : ℝ) (K : ℕ) :
    geomSum r (K + 1) = 1 + r * geomSum r K := by
  rw [geomSum, Finset.sum_range_succ' (f := fun j => r ^ j) K, geomSum]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

theorem geomSum_mono {r : ℝ} (hr : 0 ≤ r) {K L : ℕ} (h : K ≤ L) :
    geomSum r K ≤ geomSum r L := by
  induction L, h using Nat.le_induction with
  | base => exact le_rfl
  | succ L hKL ih =>
    rw [geomSum_succ]
    exact ih.trans (le_add_of_nonneg_right (pow_nonneg hr _))

theorem geomSum_tendsto_atTop {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun K : ℕ => geomSum r K) atTop atTop := by
  refine tendsto_atTop_mono (fun K => geomSum_ge_nat hr K) ?_
  exact tendsto_natCast_atTop_atTop (R := ℝ)

theorem waitWeight_zero (a g : ℝ) : waitWeight a g 0 = 1 := by
  simp [waitWeight]

theorem waitWeight_succ (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 1) = a * waitWeight a g K + g ^ (K + 1) := by
  rw [waitWeight, Finset.sum_range_succ, waitWeight]
  have h : ∑ t ∈ Finset.range (K + 1), g ^ t * a ^ (K + 1 - t) =
      ∑ t ∈ Finset.range (K + 1), a * (g ^ t * a ^ (K - t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have he : K + 1 - t = (K - t) + 1 := by omega
    rw [he, pow_succ]
    ring
  rw [h, ← Finset.mul_sum]
  simp

theorem waitWeight_closed {a g : ℝ} (h : a ≠ g) (K : ℕ) :
    waitWeight a g K = (a ^ (K + 1) - g ^ (K + 1)) / (a - g) := by
  have hmul : (a - g) * waitWeight a g K = a ^ (K + 1) - g ^ (K + 1) := by
    induction K with
    | zero => simp [waitWeight_zero]
    | succ K ih =>
      calc (a - g) * waitWeight a g (K + 1)
          = a * ((a - g) * waitWeight a g K) + (a - g) * g ^ (K + 1) := by
            rw [waitWeight_succ]; ring
        _ = a * (a ^ (K + 1) - g ^ (K + 1)) + (a - g) * g ^ (K + 1) := by rw [ih]
        _ = a ^ (K + 2) - g ^ (K + 2) := by
            rw [show K + 2 = (K + 1) + 1 by omega, pow_succ, pow_succ]
            ring
  exact (eq_div_iff (sub_ne_zero.2 h)).2 (by rw [mul_comm]; exact hmul)

theorem waitWeight_eq_of_eq {g : ℝ} (K : ℕ) :
    waitWeight g g K = (K + 1 : ℝ) * g ^ K := by
  induction K with
  | zero => simp [waitWeight_zero]
  | succ K ih =>
    rw [waitWeight_succ, ih]
    push_cast
    ring

theorem waitWeight_eq_geom {a g : ℝ} (hg : g ≠ 0) (K : ℕ) :
    waitWeight a g K = g ^ K * geomSum (a / g) (K + 1) := by
  set r : ℝ := a / g with hr
  have ha : a = g * r := by rw [hr]; field_simp [hg]
  induction K with
  | zero => simp [waitWeight_zero, geomSum_succ, geomSum_zero]
  | succ K ih =>
    rw [waitWeight_succ, ih, show K + 1 + 1 = K + 2 by omega,
      geomSum_succ_eq r (K + 1)]
    have hpow : g * g ^ K = g ^ (K + 1) := by rw [pow_succ']
    calc a * (g ^ K * geomSum r (K + 1)) + g ^ (K + 1)
        = (g * r) * (g ^ K * geomSum r (K + 1)) + g ^ (K + 1) := by rw [ha]
      _ = (g * g ^ K) * (r * geomSum r (K + 1)) + g ^ (K + 1) := by ring
      _ = g ^ (K + 1) * (r * geomSum r (K + 1)) + g ^ (K + 1) := by rw [hpow]
      _ = g ^ (K + 1) * (1 + r * geomSum r (K + 1)) := by ring

theorem waitWeight_pos {a g : ℝ} (ha : 0 ≤ a) (hg : 0 < g) (K : ℕ) :
    0 < waitWeight a g K := by
  induction K with
  | zero => simp [waitWeight_zero]
  | succ K ih =>
    rw [waitWeight_succ]
    have hgpow : 0 < g ^ (K + 1) := pow_pos hg _
    nlinarith [mul_nonneg ha ih.le]

theorem waitWeight_R_tendsto_zero {a g R : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hgR : g ≤ a)
    (hR : 0 ≤ R) (haR : a * R < 1) :
    Tendsto (fun K : ℕ => R ^ K * waitWeight a g K) atTop (nhds 0) := by
  have h0 : 0 ≤ a * R := mul_nonneg ha hR
  have hupper : Tendsto (fun K : ℕ => ((K : ℝ) + 1) * (a * R) ^ K) atTop (nhds 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one h0 haR
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one h0 haR
    have := h1.add h2
    simpa [add_mul, one_mul] using this
  have hnonneg : ∀ K : ℕ, 0 ≤ R ^ K * waitWeight a g K := fun K => by
    refine mul_nonneg (pow_nonneg hR _) ?_
    refine Finset.sum_nonneg fun t ht => ?_
    exact mul_nonneg (pow_nonneg hg _) (pow_nonneg ha _)
  refine squeeze_zero hnonneg ?_ hupper
  intro K
  have eq : R ^ K * waitWeight a g K =
      ∑ t ∈ Finset.range (K + 1), (g * R) ^ t * (a * R) ^ (K - t) := by
    rw [waitWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have e1 : (g * R) ^ t = g ^ t * R ^ t := mul_pow g R t
    have e2 : (a * R) ^ (K - t) = a ^ (K - t) * R ^ (K - t) := mul_pow a R _
    rw [e1, e2]
    have hpow : R ^ K = R ^ t * R ^ (K - t) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  rw [eq]
  calc ∑ t ∈ Finset.range (K + 1), (g * R) ^ t * (a * R) ^ (K - t)
      ≤ ∑ _t ∈ Finset.range (K + 1), (a * R) ^ K := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hgRle : g * R ≤ a * R := mul_le_mul_of_nonneg_right hgR hR
        have h1 : (g * R) ^ t ≤ (a * R) ^ t := pow_le_pow_left₀ (mul_nonneg hg hR) hgRle t
        have h2 : (a * R) ^ (K - t) * (a * R) ^ t = (a * R) ^ K := by
          rw [← pow_add]
          congr 1
          omega
        calc (g * R) ^ t * (a * R) ^ (K - t)
            ≤ (a * R) ^ t * (a * R) ^ (K - t) := by
              exact mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 _)
          _ = (a * R) ^ K := by rw [mul_comm, h2]
    _ = ((K : ℝ) + 1) * (a * R) ^ K := by
        simp [Finset.sum_const, nsmul_eq_mul]

theorem waitWeight_inv_gt_one {a g : ℝ} (ha : 0 < a) (hg : a < g) {K : ℕ} (hK : 1 ≤ K) :
    1 < (1 / g) ^ K * waitWeight a g K := by
  have hgpos : 0 < g := ha.trans hg
  have hgne : g ≠ 0 := hgpos.ne'
  rw [waitWeight_eq_geom hgne K]
  have h : (1 / g) ^ K * (g ^ K * geomSum (a / g) (K + 1)) =
      geomSum (a / g) (K + 1) := by
    rw [← mul_assoc, ← mul_pow]
    have h1 : (1 / g) * g = 1 := by field_simp [hgne]
    rw [h1, one_pow, one_mul]
  rw [h]
  have hq : 0 < a / g := div_pos ha hgpos
  have hq_le : a / g ≤ 1 := (div_le_one hgpos).2 hg.le
  have hmono : geomSum (a / g) 2 ≤ geomSum (a / g) (K + 1) :=
    geomSum_mono hq.le (by omega)
  have htwo : geomSum (a / g) 2 = 1 + a / g := by
    simp [geomSum, Finset.sum_range_succ]
  exact (htwo ▸ (show 1 < 1 + a / g by linarith)).trans_le hmono

/-- the tail `∑_{j=1}^K r^j = r + r^2 + … + r^K`. -/
noncomputable def geomTail (r : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, r ^ (j + 1)

theorem geomTail_zero (r : ℝ) : geomTail r 0 = 0 := by
  simp [geomTail]

theorem geomTail_eq_geomSum (r : ℝ) (K : ℕ) :
    geomTail r K = r * geomSum r K := by
  rw [geomTail, geomSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']

theorem geomTail_eq_geomSum_sub (r : ℝ) (K : ℕ) :
    geomTail r K = geomSum r (K + 1) - 1 := by
  rw [geomTail_eq_geomSum, geomSum_succ_eq]
  ring

theorem geomTail_ge_nat {r : ℝ} (hr : 1 ≤ r) (K : ℕ) :
    (K : ℝ) ≤ geomTail r K := by
  induction K with
  | zero => simp [geomTail_zero]
  | succ K ih =>
    rw [geomTail, show K + 1 = K + 1 by rfl, Finset.sum_range_succ]
    have hlast : 1 ≤ r ^ (K + 1) := one_le_pow₀ hr
    push_cast
    have ih' : (K : ℝ) ≤ ∑ j ∈ Finset.range K, r ^ (j + 1) := by
      simpa [geomTail] using ih
    linarith

theorem geomTail_tendsto_atTop {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun K : ℕ => geomTail r K) atTop atTop := by
  refine tendsto_atTop_mono (fun K => geomTail_ge_nat hr K) ?_
  exact tendsto_natCast_atTop_atTop (R := ℝ)

theorem geomTail_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    geomTail r K ≤ r / (1 - r) := by
  rw [geomTail_eq_geomSum]
  have h := mul_le_mul_of_nonneg_left (geomSum_le_inv hr0 hr1 K) hr0
  calc r * geomSum r K ≤ r * (1 / (1 - r)) := h
    _ = r / (1 - r) := by ring

theorem geomTail_a_div_g_le {a g : ℝ} (ha : 0 < a) (hg : a < g) (K : ℕ) :
    geomTail (a / g) K ≤ a / (g - a) := by
  have hgpos : 0 < g := ha.trans hg
  have hr0 : 0 ≤ a / g := div_pos ha hgpos |>.le
  have hr1 : a / g < 1 := (div_lt_one hgpos).2 hg
  refine (geomTail_le_of_lt_one hr0 hr1 K).trans_eq ?_
  field_simp [hgpos.ne']

/-- the count `j` stays before the end of a mere wait, with value `V0` at the end:
`V 0 = V0`, `V (j+1) = 1 + a * V j`. -/
noncomputable def waitCount (a V0 : ℝ) : ℕ → ℝ
  | 0 => V0
  | K + 1 => 1 + a * waitCount a V0 K

theorem waitCount_succ (a V0 : ℝ) (K : ℕ) :
    waitCount a V0 (K + 1) = 1 + a * waitCount a V0 K := rfl

theorem waitCount_closed (a V0 : ℝ) (K : ℕ) :
    waitCount a V0 K = geomSum a K + a ^ K * V0 := by
  induction K with
  | zero => simp [waitCount, geomSum]
  | succ K ih =>
    rw [waitCount_succ, ih, geomSum_succ_eq, pow_succ]
    ring

theorem waitCount_sub (a x y : ℝ) (K : ℕ) :
    waitCount a y K - waitCount a x K = a ^ K * (y - x) := by
  induction K with
  | zero => simp [waitCount]
  | succ K ih =>
    have hpow : a ^ (K + 1) = a * a ^ K := by rw [pow_succ']
    rw [waitCount_succ, waitCount_succ, hpow]
    calc 1 + a * waitCount a y K - (1 + a * waitCount a x K)
        = a * (waitCount a y K - waitCount a x K) := by ring
      _ = a * (a ^ K * (y - x)) := by rw [ih]
      _ = a * a ^ K * (y - x) := by ring

theorem one_le_waitCount {a V0 : ℝ} (ha : 0 ≤ a) (hV0 : 1 ≤ V0) (K : ℕ) :
    1 ≤ waitCount a V0 K := by
  induction K with
  | zero => simpa [waitCount] using hV0
  | succ K ih =>
    rw [waitCount_succ]
    have := mul_nonneg ha (zero_le_one.trans ih)
    linarith

theorem waitCount_mono {a V0 V1 : ℝ} (ha : 0 ≤ a) (h : V0 ≤ V1) (K : ℕ) :
    waitCount a V0 K ≤ waitCount a V1 K := by
  induction K with
  | zero => simpa [waitCount] using h
  | succ K ih =>
    rw [waitCount_succ, waitCount_succ]
    have h' := mul_le_mul_of_nonneg_left ih ha
    linarith

theorem rpow_neg_sub_bounds {θ x y M : ℝ} (hθ : 0 < θ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hyM : y ≤ M) :
    θ * M ^ (-(θ + 1)) * (y - x) ≤ x ^ (-θ) - y ^ (-θ) ∧
      x ^ (-θ) - y ^ (-θ) ≤ θ * (y - x) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hMpos : 0 < M := hxpos.trans_le (hxy.trans hyM)
    let f : ℝ → ℝ := fun t => t ^ (-θ)
    have hcont : ContinuousOn f (Set.Icc x y) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      exact Or.inl (ne_of_gt (hxpos.trans_le ht.1))
    have hderiv : ∀ t ∈ Set.Ioo x y,
        HasDerivAt f (-θ * t ^ (-(θ + 1))) t := by
      intro t ht
      have htpos : 0 < t := hxpos.trans ht.1
      have h := (Real.hasDerivAt_rpow_const (x := t) (p := -θ) (Or.inl htpos.ne'))
      refine h.congr_deriv ?_
      have hp : -θ - 1 = -(θ + 1) := by ring
      rw [hp]
    obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope f
      (fun t => -θ * t ^ (-(θ + 1))) hlt hcont hderiv
    have hcpos : 0 < c := hxpos.trans hc.1
    have hc1 : 1 ≤ c := hx.trans hc.1.le
    have hcM : c ≤ M := hc.2.le.trans hyM
    have hle1 : c ^ (-(θ + 1)) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hc1 (by linarith : -(θ + 1) ≤ 0)
      rwa [Real.one_rpow] at h
    have hgeM : M ^ (-(θ + 1)) ≤ c ^ (-(θ + 1)) :=
      Real.rpow_le_rpow_of_nonpos hcpos hcM (by linarith : -(θ + 1) ≤ 0)
    have hxypos : 0 < y - x := sub_pos.2 hlt
    have hslope : x ^ (-θ) - y ^ (-θ) = θ * c ^ (-(θ + 1)) * (y - x) := by
      have h := hcderiv
      rw [eq_div_iff hxypos.ne'] at h
      dsimp [f] at h
      linarith
    constructor
    · rw [hslope]
      refine mul_le_mul_of_nonneg_right ?_ hxypos.le
      exact mul_le_mul_of_nonneg_left hgeM hθ.le
    · rw [hslope, mul_assoc]
      have h1 : θ * c ^ (-(θ + 1)) ≤ θ := by
        nlinarith [mul_le_mul_of_nonneg_left hle1 hθ.le]
      have h2 := mul_le_mul_of_nonneg_right h1 hxypos.le
      simpa only [mul_assoc] using h2

/-- the loss of one moment with power `P` of the count `V`: `V^(−θ)`. -/
noncomputable def lossAt (θ V : ℝ) : ℝ := V ^ (-θ)

/-- **What a mere wait adds for a promise**: `κ (1 − g) ∑_{j=1}^K g^(−j) (c(V_j^x) − c(V_j^y))`. -/
noncomputable def promiseSum (κ g θ : ℝ) (Vx Vy : ℕ → ℝ) (K : ℕ) : ℝ :=
  κ * (1 - g) * ∑ t ∈ Finset.range K,
    (g⁻¹) ^ (t + 1) * (lossAt θ (Vx (t + 1)) - lossAt θ (Vy (t + 1)))

private theorem inv_pow_mul_pow_mul {a g Δ : ℝ} (j : ℕ) :
    (g⁻¹) ^ j * (a ^ j * Δ) = (a / g) ^ j * Δ := by
  rw [div_pow, div_eq_mul_inv, inv_pow]
  ring

/-- **Bounds for the sum of a promise over `K` stays**: if each moment's count `Vx j` is at
least 1, each `Vy j` is at most `M`, and `Vy j − Vx j = a^j Δ`, then the weighted difference of
the powers `V^(−θ)` lies between the two multiples of `geomTail (a/g) K` displayed. -/
theorem promiseSum_bounds {κ g θ M Δ a : ℝ} (hκ : 0 ≤ κ) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hΔ : 0 ≤ Δ) (ha : 0 ≤ a) {Vx Vy : ℕ → ℝ} {K : ℕ}
    (hx1 : ∀ j, 1 ≤ j → j ≤ K → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → j ≤ K → Vy j - Vx j = a ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → j ≤ K → Vy j ≤ M) :
    κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ * geomTail (a / g) K ≤
        promiseSum κ g θ Vx Vy K ∧
      promiseSum κ g θ Vx Vy K ≤
        κ * (1 - g) * θ * Δ * geomTail (a / g) K := by
  have hfac0 : 0 ≤ κ * (1 - g) := mul_nonneg hκ (sub_nonneg.2 hg1.le)
  have hinner : ∀ t ∈ Finset.range K,
      θ * M ^ (-(θ + 1)) * Δ * (a / g) ^ (t + 1) ≤
        (g⁻¹) ^ (t + 1) *
          (lossAt θ (Vx (t + 1)) - lossAt θ (Vy (t + 1))) ∧
      (g⁻¹) ^ (t + 1) *
          (lossAt θ (Vx (t + 1)) - lossAt θ (Vy (t + 1))) ≤
        θ * Δ * (a / g) ^ (t + 1) := by
    intro t ht
    have htK : t + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
    have h1 : 1 ≤ Vx (t + 1) := hx1 (t + 1) (by omega) htK
    have hMle : Vy (t + 1) ≤ M := hyM (t + 1) (by omega) htK
    have hsub' := hsub (t + 1) (by omega) htK
    have hxyle : Vx (t + 1) ≤ Vy (t + 1) := by
      have : 0 ≤ a ^ (t + 1) * Δ := mul_nonneg (pow_nonneg ha _) hΔ
      linarith
    have hb := rpow_neg_sub_bounds hθ h1 hxyle hMle
    have hfac : 0 ≤ (g⁻¹) ^ (t + 1) := pow_nonneg (inv_nonneg.2 hg0.le) _
    dsimp [lossAt]
    constructor
    · calc θ * M ^ (-(θ + 1)) * Δ * (a / g) ^ (t + 1)
          = θ * M ^ (-(θ + 1)) * ((a / g) ^ (t + 1) * Δ) := by ring
        _ = θ * M ^ (-(θ + 1)) * ((g⁻¹) ^ (t + 1) * (a ^ (t + 1) * Δ)) := by
            rw [inv_pow_mul_pow_mul (t + 1)]
        _ = (g⁻¹) ^ (t + 1) * (θ * M ^ (-(θ + 1)) * (a ^ (t + 1) * Δ)) := by ring
        _ = (g⁻¹) ^ (t + 1) * (θ * M ^ (-(θ + 1)) * (Vy (t + 1) - Vx (t + 1))) := by
            rw [hsub']
        _ ≤ (g⁻¹) ^ (t + 1) * (Vx (t + 1) ^ (-θ) - Vy (t + 1) ^ (-θ)) :=
            mul_le_mul_of_nonneg_left hb.1 hfac
    · calc (g⁻¹) ^ (t + 1) * (Vx (t + 1) ^ (-θ) - Vy (t + 1) ^ (-θ))
          ≤ (g⁻¹) ^ (t + 1) * (θ * (Vy (t + 1) - Vx (t + 1))) :=
            mul_le_mul_of_nonneg_left hb.2 hfac
        _ = (g⁻¹) ^ (t + 1) * (θ * (a ^ (t + 1) * Δ)) := by rw [hsub']
        _ = θ * Δ * (a / g) ^ (t + 1) := by
            rw [show (g⁻¹) ^ (t + 1) * (θ * (a ^ (t + 1) * Δ)) =
              θ * ((g⁻¹) ^ (t + 1) * (a ^ (t + 1) * Δ)) by ring,
              inv_pow_mul_pow_mul (t + 1)]
            ring
  have hsum_lo : θ * M ^ (-(θ + 1)) * Δ * geomTail (a / g) K ≤
      ∑ t ∈ Finset.range K,
        (g⁻¹) ^ (t + 1) *
          (lossAt θ (Vx (t + 1)) - lossAt θ (Vy (t + 1))) := by
    rw [geomTail, Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => (hinner t ht).1
  have hsum_hi : (∑ t ∈ Finset.range K,
        (g⁻¹) ^ (t + 1) *
          (lossAt θ (Vx (t + 1)) - lossAt θ (Vy (t + 1)))) ≤
      θ * Δ * geomTail (a / g) K := by
    rw [geomTail, Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => (hinner t ht).2
  constructor
  · calc κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ * geomTail (a / g) K
        = (κ * (1 - g)) * (θ * M ^ (-(θ + 1)) * Δ * geomTail (a / g) K) := by ring
      _ ≤ (κ * (1 - g)) * (∑ t ∈ Finset.range K,
            (g⁻¹) ^ (t + 1) *
              (lossAt θ (Vx (t + 1)) - lossAt θ (Vy (t + 1)))) :=
          mul_le_mul_of_nonneg_left hsum_lo hfac0
      _ = promiseSum κ g θ Vx Vy K := by rw [promiseSum]
  · calc promiseSum κ g θ Vx Vy K
        = (κ * (1 - g)) * (∑ t ∈ Finset.range K,
            (g⁻¹) ^ (t + 1) *
              (lossAt θ (Vx (t + 1)) - lossAt θ (Vy (t + 1)))) := by rw [promiseSum]
      _ ≤ (κ * (1 - g)) * (θ * Δ * geomTail (a / g) K) :=
          mul_le_mul_of_nonneg_left hsum_hi hfac0
      _ = κ * (1 - g) * θ * Δ * geomTail (a / g) K := by ring

theorem geomTail_one (K : ℕ) : geomTail 1 K = (K : ℝ) := by
  simp [geomTail]

/-- **A promise with `a < g` counts for a bounded amount, however long the wait**: the loss sum
is at most `κ (1 − g) θ Δ a/(g − a)`. -/
theorem promiseSum_le_of_lt {κ g θ M Δ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hag : a < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hΔ : 0 ≤ Δ) {Vx Vy : ℕ → ℝ} {K : ℕ}
    (hx1 : ∀ j, 1 ≤ j → j ≤ K → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → j ≤ K → Vy j - Vx j = a ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → j ≤ K → Vy j ≤ M) :
    promiseSum κ g θ Vx Vy K ≤ κ * (1 - g) * θ * Δ * (a / (g - a)) := by
  have hg0 : 0 < g := ha.trans hag
  have hb := (promiseSum_bounds hκ hg0 hg1 hθ hΔ ha.le hx1 hsub hyM).2
  have hfac : 0 ≤ κ * (1 - g) * θ * Δ :=
    mul_nonneg (mul_nonneg (mul_nonneg hκ (sub_nonneg.2 hg1.le)) hθ.le) hΔ
  calc promiseSum κ g θ Vx Vy K
      ≤ κ * (1 - g) * θ * Δ * geomTail (a / g) K := hb
    _ ≤ κ * (1 - g) * θ * Δ * (a / (g - a)) :=
        mul_le_mul_of_nonneg_left (geomTail_a_div_g_le ha hag K) hfac

/-- **A promise with `g ≤ a` counts for more than any bound, however long the wait**: its loss
sum tends to infinity with `K`. -/
theorem promiseSum_tendsto_atTop_of_ge {κ g θ M Δ a : ℝ} (hκ : 0 < κ) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hM : 1 ≤ M) (hΔ : 0 < Δ) (hga : g ≤ a) (ha : 0 < a)
    {Vx Vy : ℕ → ℝ} (hx1 : ∀ j, 1 ≤ j → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → Vy j - Vx j = a ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → Vy j ≤ M) :
    Tendsto (fun K : ℕ => promiseSum κ g θ Vx Vy K) atTop atTop := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hfac : 0 < κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ := by
    have h1 : 0 < 1 - g := sub_pos.2 hg1
    have hpow : 0 < M ^ (-(θ + 1)) := Real.rpow_pos_of_pos hMpos _
    positivity
  have hr1 : 1 ≤ a / g := (le_div_iff₀ hg0).2 (by linarith)
  have hpoint : ∀ K : ℕ,
      (κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ) * (K : ℝ) ≤
        promiseSum κ g θ Vx Vy K := by
    intro K
    have hb := (promiseSum_bounds hκ.le hg0 hg1 hθ hΔ.le ha.le
      (fun j hj _ => hx1 j hj) (fun j hj _ => hsub j hj) (fun j hj _ => hyM j hj)
      (K := K)).1
    have hgeom : (K : ℝ) ≤ geomTail (a / g) K := geomTail_ge_nat hr1 K
    calc (κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ) * (K : ℝ)
        ≤ (κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ) * geomTail (a / g) K :=
          mul_le_mul_of_nonneg_left hgeom hfac.le
      _ ≤ promiseSum κ g θ Vx Vy K := hb
  refine tendsto_atTop_mono hpoint ?_
  exact Filter.Tendsto.const_mul_atTop hfac
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem exp_wait_lt {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    Real.exp (-(ζ * ωH * d)) < Real.exp (-(ωr * d)) ↔ ωr < ζ * ωH := by
  rw [Real.exp_lt_exp]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem exp_wait_le {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    Real.exp (-(ωr * d)) ≤ Real.exp (-(ζ * ωH * d)) ↔ ζ * ωH ≤ ωr := by
  rw [Real.exp_le_exp]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem exp_wait_eq {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    Real.exp (-(ζ * ωH * d)) = Real.exp (-(ωr * d)) ↔ ζ * ωH = ωr := by
  rw [Real.exp_eq_exp]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- the discount factor of a person for one unit of time, `γ_h = e^(−ω_H)`. -/
noncomputable def gammaH (ωH : ℝ) : ℝ := Real.exp (-ωH)

/-- the discount factor of the robot for one unit of time, `γ_r = e^(−ω_r)`. -/
noncomputable def gammaR (ωr : ℝ) : ℝ := Real.exp (-ωr)

theorem gammaH_rpow (ωH ζ : ℝ) : gammaH ωH ^ ζ = Real.exp (-(ζ * ωH)) := by
  rw [gammaH, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

theorem gammaH_rpow_lt_gammaR_iff {ζ ωH ωr : ℝ} :
    gammaH ωH ^ ζ < gammaR ωr ↔ ωr < ζ * ωH := by
  rw [gammaH_rpow, gammaR, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

theorem gammaR_le_gammaH_rpow_iff {ζ ωH ωr : ℝ} :
    gammaR ωr ≤ gammaH ωH ^ ζ ↔ ζ * ωH ≤ ωr := by
  rw [gammaH_rpow, gammaR, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

theorem gammaH_rpow_eq_gammaR_iff {ζ ωH ωr : ℝ} :
    gammaH ωH ^ ζ = gammaR ωr ↔ ζ * ωH = ωr := by
  rw [gammaH_rpow, gammaR, Real.exp_eq_exp]
  constructor <;> intro h <;> linarith

/-- **Axiom B at a mere wait, in the sums**: every asset whose growth `R` satisfies `a R < 1`
pays at most as much as a release at once after sufficiently many stays, exactly if `g ≤ a`. -/
theorem waitB_iff {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    (∀ R : ℝ, 0 < R → a * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight a g K ≤ 1) ↔ g ≤ a := by
  constructor
  · intro hB
    by_contra hga
    have hlt : a < g := lt_of_not_ge hga
    have hRpos : 0 < 1 / g := one_div_pos.2 hg
    have haR : a * (1 / g) < 1 := by
      rw [mul_one_div, div_lt_one hg]
      exact hlt
    obtain ⟨K0, hK0⟩ := hB (1 / g) hRpos haR
    have hgt := waitWeight_inv_gt_one ha hlt (K := max K0 1) (le_max_right _ _)
    have hle := hK0 (max K0 1) (le_max_left _ _)
    linarith
  · intro hga R hR haR
    have h := waitWeight_R_tendsto_zero ha.le hg.le hga hR.le haR
    have hev : ∀ᶠ K : ℕ in atTop, R ^ K * waitWeight a g K < 1 :=
      h.eventually (Iio_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K0, hK0⟩ := hev
    exact ⟨K0, fun K hK => (hK0 K hK).le⟩

theorem waitB_exp_iff {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    (∀ R : ℝ, 0 < R → Real.exp (-(ζ * ωH * d)) * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) K ≤ 1) ↔
      ζ * ωH ≤ ωr := by
  have h := waitB_iff (a := Real.exp (-(ζ * ωH * d))) (g := Real.exp (-(ωr * d)))
    (Real.exp_pos _) (Real.exp_pos _)
  exact h.trans (exp_wait_le hd)

/-- **Axiom A at a mere wait, in the sums**: the loss sums of all promises with initial gain `Δ`
are bounded above exactly when `a < g`. -/
theorem promiseSum_bounded_iff {κ g θ M Δ a : ℝ} (hκ : 0 < κ) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hM : 1 ≤ M) (hΔ : 0 < Δ) (ha : 0 < a) {Vx Vy : ℕ → ℝ}
    (hx1 : ∀ j, 1 ≤ j → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → Vy j - Vx j = a ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → Vy j ≤ M) :
    (∃ C : ℝ, ∀ K : ℕ, promiseSum κ g θ Vx Vy K ≤ C) ↔ a < g := by
  constructor
  · intro hbdd
    by_contra hlt
    have hge : g ≤ a := le_of_not_gt hlt
    have ht := promiseSum_tendsto_atTop_of_ge hκ hg0 hg1 hθ hM hΔ hge ha hx1 hsub hyM
    obtain ⟨C, hC⟩ := hbdd
    have hev : ∀ᶠ K : ℕ in atTop, C < promiseSum κ g θ Vx Vy K :=
      ht.eventually (Ioi_mem_atTop C)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K0, hK0⟩ := hev
    linarith [hK0 K0 le_rfl, hC K0]
  · intro hlt
    refine ⟨κ * (1 - g) * θ * Δ * (a / (g - a)), fun K => ?_⟩
    exact promiseSum_le_of_lt hκ.le ha hlt hg1 hθ hΔ.le
      (fun j hj _ => hx1 j hj) (fun j hj _ => hsub j hj) (fun j hj _ => hyM j hj)

theorem geomSum_strict_of_one_lt {r : ℝ} (hr : 1 < r) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) + 1 < geomSum r (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
    have h2 : geomSum r 2 = 1 + r := by
      simp [geomSum, Finset.sum_range_succ]
    rw [h2]
    push_cast
    linarith
  | succ K hK ih =>
    rw [geomSum_succ]
    have hpow : 1 < r ^ (K + 1) := one_lt_pow₀ hr (by omega)
    push_cast at ih ⊢
    linarith

/-- **The greater of the two excesses is at least `K + 1`**, and equality holds only at
`r = 1`. -/
theorem geomSum_max_eq_iff {r : ℝ} (hr : 0 < r) {K : ℕ} (hK : 1 ≤ K) :
    max (geomSum r (K + 1)) (geomSum r⁻¹ (K + 1)) = (K : ℝ) + 1 ↔ r = 1 := by
  constructor
  · intro hmax
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hrinv : 1 < r⁻¹ := (one_lt_inv₀ hr).2 hlt
      have hgt' := geomSum_strict_of_one_lt hrinv hK
      have hle : geomSum r⁻¹ (K + 1) ≤ (K : ℝ) + 1 := hmax ▸ le_max_right _ _
      linarith
    · have hgt' := geomSum_strict_of_one_lt hgt hK
      have hle : geomSum r (K + 1) ≤ (K : ℝ) + 1 := hmax ▸ le_max_left _ _
      linarith
  · intro h
    subst h
    simp [geomSum]

theorem geomSum_max_ge {r : ℝ} (hr : 0 < r) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) + 1 ≤ max (geomSum r (K + 1)) (geomSum r⁻¹ (K + 1)) := by
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · have hrinv : 1 < r⁻¹ := (one_lt_inv₀ hr).2 hlt
    exact (geomSum_strict_of_one_lt hrinv hK).le.trans (le_max_right _ _)
  · subst heq
    simp [geomSum]
  · exact (geomSum_strict_of_one_lt hgt hK).le.trans (le_max_left _ _)

/-- **At `a = g` the loss sum grows in proportion to the wait**: its bounds are linear in
`K`. -/
theorem promiseSum_at_eq_bounds {κ g θ M Δ : ℝ} (hκ : 0 ≤ κ) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hΔ : 0 ≤ Δ) {Vx Vy : ℕ → ℝ} {K : ℕ}
    (hx1 : ∀ j, 1 ≤ j → j ≤ K → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → j ≤ K → Vy j - Vx j = g ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → j ≤ K → Vy j ≤ M) :
    κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ * (K : ℝ) ≤ promiseSum κ g θ Vx Vy K ∧
      promiseSum κ g θ Vx Vy K ≤ κ * (1 - g) * θ * Δ * (K : ℝ) := by
  have hb := promiseSum_bounds hκ hg0 hg1 hθ hΔ hg0.le hx1 hsub hyM
  have hratio : g / g = 1 := div_self hg0.ne'
  rw [hratio, geomTail_one] at hb
  exact hb

theorem waitA_gamma_iff {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    Real.exp (-(ζ * ωH * d)) < Real.exp (-(ωr * d)) ↔ gammaH ωH ^ ζ < gammaR ωr := by
  rw [exp_wait_lt hd, gammaH_rpow_lt_gammaR_iff]

theorem waitB_sum_gamma_iff {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    (∀ R : ℝ, 0 < R → Real.exp (-(ζ * ωH * d)) * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) K ≤ 1) ↔
      gammaR ωr ≤ gammaH ωH ^ ζ := by
  rw [waitB_exp_iff hd, ← gammaR_le_gammaH_rpow_iff]

theorem waitWeight_comm (a g : ℝ) (K : ℕ) :
    waitWeight a g K = waitWeight g a K := by
  rw [waitWeight, waitWeight,
    ← Finset.sum_range_reflect (fun t => g ^ t * a ^ (K - t)) (K + 1)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have h1 : K + 1 - 1 - t = K - t := by omega
  have h2 : K - (K - t) = t := by omega
  rw [h1, h2]
  ring

theorem waitWeight_R_tendsto_zero_of_mul_lt_one {a g R : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hag : a ≤ g) (hR : 0 ≤ R) (hgR : g * R < 1) :
    Tendsto (fun K : ℕ => R ^ K * waitWeight a g K) atTop (nhds 0) := by
  simpa [waitWeight_comm a g] using
    (waitWeight_R_tendsto_zero (a := g) (g := a) (R := R) hg ha hag hR hgR)

/-- **Axiom B when only assets with growth `R ≤ Rmax` are asked**: the sum condition holds
exactly if `g ≤ a`, or if the bound `Rmax` stays below `1/g`. -/
theorem waitB_restricted_iff {a g Rmax : ℝ} (ha : 0 < a) (hg : 0 < g) :
    (∀ R : ℝ, 0 < R → R ≤ Rmax → a * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight a g K ≤ 1) ↔ g ≤ a ∨ Rmax < 1 / g := by
  constructor
  · intro h
    by_cases hga : g ≤ a
    · exact Or.inl hga
    · right
      by_contra hRnot
      have hlt : a < g := lt_of_not_ge hga
      have hle : 1 / g ≤ Rmax := le_of_not_gt hRnot
      have hRpos : 0 < 1 / g := one_div_pos.2 hg
      have haR : a * (1 / g) < 1 := by
        rw [mul_one_div, div_lt_one hg]
        exact hlt
      obtain ⟨K0, hK0⟩ := h (1 / g) hRpos hle haR
      have hgt := waitWeight_inv_gt_one ha hlt (K := max K0 1) (le_max_right _ _)
      have hle1 := hK0 (max K0 1) (le_max_left _ _)
      linarith
  · intro hcase R hRpos hRle haR
    have hlim : Tendsto (fun K : ℕ => R ^ K * waitWeight a g K) atTop (nhds 0) := by
      rcases le_or_gt g a with hga | hlt
      · exact waitWeight_R_tendsto_zero ha.le hg.le hga hRpos.le haR
      · have hag : a ≤ g := hlt.le
        rcases hcase with hcase | hRmax
        · exact absurd hcase (not_le.2 hlt)
        · have hgRlt : g * R < 1 := by
            have h1 : g * R ≤ g * Rmax := mul_le_mul_of_nonneg_left hRle hg.le
            have h2 : g * Rmax < 1 := by
              have := mul_lt_mul_of_pos_left hRmax hg
              rwa [mul_one_div_cancel hg.ne'] at this
            linarith
          exact waitWeight_R_tendsto_zero_of_mul_lt_one ha.le hg.le hag hRpos.le hgRlt
    have hev : ∀ᶠ K : ℕ in atTop, R ^ K * waitWeight a g K < 1 :=
      hlim.eventually (Iio_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K0, hK0⟩ := hev
    exact ⟨K0, fun K hK => (hK0 K hK).le⟩

/-- **Other options that grow at rate `β`** in the sum model of Axiom B: with `Rmax = e^(r̄ d)`,
the sum condition holds exactly when `r̄ < ω_r` or `ζ ω_H ≤ ω_r`. -/
theorem waitB_restricted_exp_iff {ζ ωH ωr rbar d : ℝ} (hd : 0 < d) :
    (∀ R : ℝ, 0 < R → R ≤ Real.exp (rbar * d) →
        Real.exp (-(ζ * ωH * d)) * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) K ≤ 1) ↔
      rbar < ωr ∨ ζ * ωH ≤ ωr := by
  have h := waitB_restricted_iff (a := Real.exp (-(ζ * ωH * d)))
    (g := Real.exp (-(ωr * d))) (Rmax := Real.exp (rbar * d))
    (Real.exp_pos _) (Real.exp_pos _)
  rw [h]
  have hga : Real.exp (-(ωr * d)) ≤ Real.exp (-(ζ * ωH * d)) ↔ ζ * ωH ≤ ωr :=
    exp_wait_le hd
  have hR : Real.exp (rbar * d) < 1 / Real.exp (-(ωr * d)) ↔ rbar < ωr := by
    rw [one_div, ← Real.exp_neg (-(ωr * d)), neg_neg, Real.exp_lt_exp]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hga, hR]
  exact or_comm

/-- **Choices during the wait**: if each stay gives `m` choices and goals are courses of events,
the factor is `m a` in place of `a`; then `m a < g` exactly if `ω_r + ln(m)/d < ζ ω_H`. -/
theorem choices_course_A_iff {m ζ ωH ωr d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    m * Real.exp (-(ζ * ωH * d)) < Real.exp (-(ωr * d)) ↔
      ωr + Real.log m / d < ζ * ωH := by
  have he : m * Real.exp (-(ζ * ωH * d)) = Real.exp (Real.log m + -(ζ * ωH * d)) := by
    rw [Real.exp_add, Real.exp_log hm]
  rw [he, Real.exp_lt_exp]
  constructor
  · intro h
    have h1 : (ωr + Real.log m / d) * d < (ζ * ωH) * d := by
      have h2 : ωr * d + Real.log m < ζ * ωH * d := by linarith
      have h3 : (ωr + Real.log m / d) * d = ωr * d + Real.log m := by
        field_simp [hd.ne']
      linarith
    exact lt_of_mul_lt_mul_right h1 hd.le
  · intro h
    have h1 : (ωr + Real.log m / d) * d < (ζ * ωH) * d :=
      mul_lt_mul_of_pos_right h hd
    have h2 : (ωr + Real.log m / d) * d = ωr * d + Real.log m := by
      field_simp [hd.ne']
    linarith


/-- **Axiom B when the other options grow at rate `β`**: the discount of the person's loss is
`e^(−(ω_r + (1 + η/ζ)β) d)` in place of `e^(−ω_r d)`; the sum condition holds exactly if
`ζ ω_H ≤ ω_r + (1 + η/ζ) β`. -/
theorem waitB_growth_exp_iff {ζ η β ωH ωr d : ℝ} (hd : 0 < d) :
    (∀ R : ℝ, 0 < R → Real.exp (-(ζ * ωH * d)) * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight (Real.exp (-(ζ * ωH * d)))
          (Real.exp (-((ωr + (1 + η / ζ) * β) * d))) K ≤ 1) ↔
      ζ * ωH ≤ ωr + (1 + η / ζ) * β := by
  have h := waitB_iff (a := Real.exp (-(ζ * ωH * d)))
    (g := Real.exp (-((ωr + (1 + η / ζ) * β) * d))) (Real.exp_pos _) (Real.exp_pos _)
  rw [h]
  exact exp_wait_le hd

/-- **Axioms A and B together, with other options that grow at rate `β`**: they hold exactly for
`ω_r < ζ ω_H ≤ ω_r + (1 + η/ζ) β`. This is the first range of Section 5 of the note. -/
theorem waitA_and_waitB_growth_iff {ζ η β ωH ωr d : ℝ} (hd : 0 < d) :
    (gammaH ωH ^ ζ < gammaR ωr ∧
      ∀ R : ℝ, 0 < R → Real.exp (-(ζ * ωH * d)) * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight (Real.exp (-(ζ * ωH * d)))
          (Real.exp (-((ωr + (1 + η / ζ) * β) * d))) K ≤ 1) ↔
      ωr < ζ * ωH ∧ ζ * ωH ≤ ωr + (1 + η / ζ) * β := by
  rw [gammaH_rpow_lt_gammaR_iff, waitB_growth_exp_iff hd]

/-- **Axioms A and B together, with a bound `r̄` on the growth of the asset**: they hold exactly
for `r̄ < ω_r < ζ ω_H`, that is `γ_h^ζ < γ_r < e^(−r̄)`. This is the second range of Section 5
of the note. -/
theorem waitA_and_waitB_restricted_iff {ζ ωH ωr rbar d : ℝ} (hd : 0 < d) :
    (gammaH ωH ^ ζ < gammaR ωr ∧
      ∀ R : ℝ, 0 < R → R ≤ Real.exp (rbar * d) →
        Real.exp (-(ζ * ωH * d)) * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
          R ^ K * waitWeight (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) K ≤ 1) ↔
      rbar < ωr ∧ ωr < ζ * ωH := by
  rw [gammaH_rpow_lt_gammaR_iff, waitB_restricted_exp_iff hd]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h2, h1⟩
    · exact absurd h1 (not_lt.mpr h2)
  · rintro ⟨h1, h2⟩
    exact ⟨h2, Or.inl h1⟩


/-- **Axiom B fails when `a < g`**: at the growth rate `R = 1/g`, for which `a R < 1`, a release
after any positive number of stays pays more than a release at once, `R^K w(K) > 1`. -/
theorem waitB_fails_witness {a g : ℝ} (ha : 0 < a) (hag : a < g) :
    ∃ R : ℝ, 0 < R ∧ a * R < 1 ∧ ∀ K : ℕ, 1 ≤ K → 1 < R ^ K * waitWeight a g K := by
  have hgpos : 0 < g := ha.trans hag
  refine ⟨1 / g, one_div_pos.2 hgpos, ?_, fun K hK => waitWeight_inv_gt_one ha hag hK⟩
  rw [mul_one_div, div_lt_one hgpos]
  exact hag


/-- **Axiom C(β) in numbers**: for `ζ, η, ω_r > 0` and `ω_H ≥ 0`, the best plan of a stock
leaves people `(1/ζ) log₂ (1 + (ζ + η) ω_H / ω_r)` bits below free use; this is at most `β`
exactly if `ω_H / ω_r ≤ (2^(ζβ) − 1)/(ζ + η)`. -/
theorem bits_held_iff {ζ η ωH ωr β : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 ≤ ωH)
    (hωr : 0 < ωr) :
    (1 / ζ) * Real.logb 2 (1 + (ζ + η) * ωH / ωr) ≤ β ↔
      ωH / ωr ≤ (2 ^ (ζ * β) - 1) / (ζ + η) := by
  have hζη : 0 < ζ + η := by linarith
  set X : ℝ := 1 + (ζ + η) * ωH / ωr with hX
  have hXpos : 0 < X := by
    rw [hX]
    have h1 : 0 ≤ (ζ + η) * ωH / ωr := by positivity
    linarith
  have hlog1 : (1 / ζ) * Real.logb 2 X ≤ β ↔ Real.logb 2 X ≤ ζ * β := by
    constructor
    · intro h
      calc Real.logb 2 X = ζ * ((1 / ζ) * Real.logb 2 X) := by field_simp
        _ ≤ ζ * β := mul_le_mul_of_nonneg_left h hζ.le
    · intro h
      calc (1 / ζ) * Real.logb 2 X ≤ (1 / ζ) * (ζ * β) :=
            mul_le_mul_of_nonneg_left h (one_div_pos.2 hζ).le
        _ = β := by field_simp
  rw [hlog1, Real.logb_le_iff_le_rpow one_lt_two hXpos]
  have hXiff : X ≤ 2 ^ (ζ * β) ↔ ωH / ωr ≤ (2 ^ (ζ * β) - 1) / (ζ + η) := by
    rw [hX]
    have heq : (ζ + η) * ωH / ωr = (ζ + η) * (ωH / ωr) := by ring
    rw [heq]
    have e1 : 1 + (ζ + η) * (ωH / ωr) ≤ 2 ^ (ζ * β) ↔
        (ζ + η) * (ωH / ωr) ≤ 2 ^ (ζ * β) - 1 := by
      constructor <;> intro h <;> linarith
    rw [e1, le_div_iff₀ hζη]
    rw [mul_comm (ζ + η) (ωH / ωr)]
  exact hXiff


/-- **When A and C(β) leave a range** (Section 7 of the note): there is a ratio
`x = ω_H/ω_r` with `1/ζ < x ≤ (2^(ζβ) − 1)/(ζ + η)` exactly if
`β > (1/ζ) log₂ (2 + η/ζ)`. -/
theorem range_nonempty_iff {ζ η β : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    (∃ x : ℝ, 1 / ζ < x ∧ x ≤ (2 ^ (ζ * β) - 1) / (ζ + η)) ↔
      (1 / ζ) * Real.logb 2 (2 + η / ζ) < β := by
  have hζη : 0 < ζ + η := by linarith
  have hpos : 0 < 2 + η / ζ := by positivity
  have hlog : (1 / ζ) * Real.logb 2 (2 + η / ζ) < β ↔
      Real.logb 2 (2 + η / ζ) < ζ * β := by
    constructor
    · intro h
      calc Real.logb 2 (2 + η / ζ)
          = ζ * ((1 / ζ) * Real.logb 2 (2 + η / ζ)) := by field_simp
        _ < ζ * β := mul_lt_mul_of_pos_left h hζ
    · intro h
      calc (1 / ζ) * Real.logb 2 (2 + η / ζ) < (1 / ζ) * (ζ * β) :=
            mul_lt_mul_of_pos_left h (one_div_pos.2 hζ)
        _ = β := by field_simp
  rw [hlog, Real.logb_lt_iff_lt_rpow one_lt_two hpos]
  constructor
  · rintro ⟨x, h1, h2⟩
    have h3 : 1 / ζ < (2 ^ (ζ * β) - 1) / (ζ + η) := lt_of_lt_of_le h1 h2
    rw [div_lt_iff₀ hζ] at h3
    have h4 : ζ + η < ζ * (2 ^ (ζ * β) - 1) := by
      have h5 : (1 : ℝ) * (ζ + η) <
          ((2 ^ (ζ * β) - 1) / (ζ + η) * ζ) * (ζ + η) :=
        mul_lt_mul_of_pos_right h3 hζη
      have h6 : ((2 ^ (ζ * β) - 1) / (ζ + η) * ζ) * (ζ + η) = ζ * (2 ^ (ζ * β) - 1) := by
        field_simp
      linarith
    have h5 : ζ * (2 + η / ζ) < ζ * 2 ^ (ζ * β) := by
      have h6 : ζ * (2 + η / ζ) = 2 * ζ + η := by field_simp
      have h7 : ζ * (2 ^ (ζ * β) - 1) = ζ * 2 ^ (ζ * β) - ζ := by ring
      nlinarith
    exact lt_of_mul_lt_mul_left h5 hζ.le
  · intro h
    have h1 : 2 + η / ζ < 2 ^ (ζ * β) := h
    have h2 : 1 / ζ < (2 ^ (ζ * β) - 1) / (ζ + η) := by
      rw [div_lt_iff₀ hζ]
      have h3 : ζ * (2 + η / ζ) < ζ * 2 ^ (ζ * β) := mul_lt_mul_of_pos_left h1 hζ
      have h4 : ζ * (2 + η / ζ) = 2 * ζ + η := by field_simp
      rw [div_mul_eq_mul_div, one_lt_div hζη]
      nlinarith
    exact ⟨(2 ^ (ζ * β) - 1) / (ζ + η), h2, le_rfl⟩


/-- **A margin in A is cheap in C**: if a promise counts for the time `τ` at most,
`ζ ω_H = ω_r + 1/τ`, the bits held back are `(1/ζ) log₂ (1 + (1 + η/ζ)(1 + 1/(ω_r τ)))`. -/
theorem bits_held_margin {ζ η ωH ωr τ : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hωr : 0 < ωr)
    (hτ : 0 < τ) (hmargin : ζ * ωH = ωr + 1 / τ) :
    (1 / ζ) * Real.logb 2 (1 + (ζ + η) * ωH / ωr) =
      (1 / ζ) * Real.logb 2 (1 + (1 + η / ζ) * (1 + 1 / (ωr * τ))) := by
  congr 1
  have h : (ζ + η) * ωH / ωr = (1 + η / ζ) * (1 + 1 / (ωr * τ)) := by
    have hmargin' : ζ * ωH * τ = ωr * τ + 1 := by
      rw [hmargin]; field_simp
    field_simp [hζ.ne', hωr.ne', hτ.ne']
    nlinarith [hmargin']
  rw [h]

/-- **Each doubling of the horizon costs less than `1/ζ` bits**: replacing `ω_r` by `ω_r/2` in
the bits of the margin formula raises them by less than `1/ζ`. -/
theorem bits_held_margin_doubling {ζ η ωr τ : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hωr : 0 < ωr)
    (hτ : 0 < τ) :
    (1 / ζ) * Real.logb 2 (1 + (1 + η / ζ) * (1 + 1 / (ωr / 2 * τ))) <
      (1 / ζ) * Real.logb 2 (1 + (1 + η / ζ) * (1 + 1 / (ωr * τ))) + 1 / ζ := by
  have hA : 0 < 1 + η / ζ := by positivity
  set u : ℝ := 1 + (1 + η / ζ) * (1 + 1 / (ωr * τ)) with hu
  set v : ℝ := 1 + (1 + η / ζ) * (1 + 1 / (ωr / 2 * τ)) with hv
  have hu0 : 0 < u := by rw [hu]; positivity
  have hv0 : 0 < v := by rw [hv]; positivity
  have hvu : v < 2 * u := by
    rw [hu, hv]
    have e1 : 1 / (ωr / 2 * τ) = 2 * (1 / (ωr * τ)) := by
      field_simp
    rw [e1]
    have hpos : 0 < 1 / (ωr * τ) := by positivity
    nlinarith [hA, hpos]
  have hlog : Real.logb 2 v < Real.logb 2 u + 1 := by
    have h1 : Real.logb 2 v < Real.logb 2 (2 * u) := Real.logb_lt_logb one_lt_two hv0 hvu
    have h2 : Real.logb 2 (2 * u) = Real.logb 2 2 + Real.logb 2 u :=
      Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hu0.ne'
    rw [h2] at h1
    rw [Real.logb_self_eq_one one_lt_two] at h1
    linarith
  calc (1 / ζ) * Real.logb 2 v
      < (1 / ζ) * (Real.logb 2 u + 1) := mul_lt_mul_of_pos_left hlog (one_div_pos.2 hζ)
    _ = (1 / ζ) * Real.logb 2 u + 1 / ζ := by ring


/-- **The growth rates that break Axiom B fill the interval `ω_r ≤ r < ζ ω_H`** (Section 4 of
the note): at `R = e^(r d)` with `ω_r ≤ r < ζ ω_H` one has `a R < 1`, and `R^K w(K) > 1` for
all `K ≥ 1`, so a release after `K` stays beats a release at once for every `K ≥ 1`. -/
theorem waitB_rate_breaks {ζ ωH ωr d r : ℝ} (hd : 0 < d) (hωr : ωr ≤ r) (hr : r < ζ * ωH) :
    Real.exp (-(ζ * ωH * d)) * Real.exp (r * d) < 1 ∧
      ∀ K0 : ℕ, ∃ K ≥ K0, 1 <
        (Real.exp (r * d)) ^ K *
          waitWeight (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) K := by
  set a : ℝ := Real.exp (-(ζ * ωH * d)) with ha_def
  set g : ℝ := Real.exp (-(ωr * d)) with hg_def
  set R : ℝ := Real.exp (r * d) with hR_def
  have ha0 : 0 < a := Real.exp_pos _
  have hg0 : 0 < g := Real.exp_pos _
  have hR0 : 0 < R := Real.exp_pos _
  constructor
  · rw [← Real.exp_add]
    rw [Real.exp_lt_one_iff]
    nlinarith
  · intro K0
    refine ⟨max K0 1, le_max_left _ _, ?_⟩
    set K : ℕ := max K0 1 with hK_def
    have hK1 : 1 ≤ K := le_max_right _ _
    have hw : g ^ K ≤ waitWeight a g K := by
      rw [waitWeight]
      have hmem : K ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_self K)
      have h := Finset.single_le_sum (f := fun t => g ^ t * a ^ (K - t))
        (fun t _ => mul_nonneg (pow_nonneg hg0.le _) (pow_nonneg ha0.le _)) hmem
      simpa using h
    have hRg : 1 ≤ R * g := by
      rw [← Real.exp_add]
      rw [Real.one_le_exp_iff]
      nlinarith
    rcases eq_or_lt_of_le hRg with heq | hgt
    · have hRg1 : R * g = 1 := heq.symm
      have hstrict : g ^ K < waitWeight a g K := by
        have hsplit : waitWeight a g K =
            (∑ t ∈ Finset.range K, g ^ t * a ^ (K - t)) + g ^ K := by
          rw [waitWeight, Finset.sum_range_succ]
          simp
        have hpos : 0 < ∑ t ∈ Finset.range K, g ^ t * a ^ (K - t) := by
          refine Finset.sum_pos (fun t _ => mul_pos (pow_pos hg0 _) (pow_pos ha0 _)) ?_
          exact ⟨0, Finset.mem_range.mpr (by omega)⟩
        linarith
      calc (1 : ℝ) = R ^ K * g ^ K := by rw [← mul_pow, hRg1, one_pow]
        _ < R ^ K * waitWeight a g K := mul_lt_mul_of_pos_left hstrict (pow_pos hR0 K)
    · have h1 : 1 < (R * g) ^ K := one_lt_pow₀ hgt (by omega)
      calc (1 : ℝ) < (R * g) ^ K := h1
        _ = R ^ K * g ^ K := by rw [mul_pow]
        _ ≤ R ^ K * waitWeight a g K := mul_le_mul_of_nonneg_left hw (pow_nonneg hR0.le K)



/-- **The ban at the start of the best plan, `T₀` of Theorem C, is positive** for all positive
rates: `T₀ = ln(1 + η/ζ + ω_r/(ζω_H)) / (ω_r + ηω_H) > 0`. -/
theorem theoremC_T0_pos {ζ η ωH ωr : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH)
    (hωr : 0 < ωr) :
    0 < Real.log (1 + η / ζ + ωr / (ζ * ωH)) / (ωr + η * ωH) := by
  apply div_pos _ (by positivity)
  apply Real.log_pos
  have h1 : 0 < η / ζ := by positivity
  have h2 : 0 < ωr / (ζ * ωH) := by positivity
  linarith

/-- **The bits held back in the best plan of Theorem C are positive** for all positive rates:
`(1/ζ) log₂ (1 + (ζ + η) ω_H / ω_r) > 0`. -/
theorem bits_held_pos {ζ η ωH ωr : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH)
    (hωr : 0 < ωr) :
    0 < (1 / ζ) * Real.logb 2 (1 + (ζ + η) * ωH / ωr) := by
  apply mul_pos (one_div_pos.2 hζ)
  apply Real.logb_pos one_lt_two
  have h1 : 0 < (ζ + η) * ωH / ωr := by positivity
  linarith


/-- **The geometric sum converges**: for `0 ≤ r < 1`, `geomSum r K → 1/(1 − r)`. -/
theorem geomSum_tendsto_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun K : ℕ => geomSum r K) atTop (nhds (1 / (1 - r))) := by
  have h1 : 1 - r ≠ 0 := by linarith
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h3 : Tendsto (fun K : ℕ => (1 - r ^ K) / (1 - r)) atTop (nhds ((1 - 0) / (1 - r))) :=
    (tendsto_const_nhds.sub h2).div_const (1 - r)
  rw [sub_zero] at h3
  refine h3.congr fun K => ?_
  rw [← geomSum_mul_one_sub r K]
  field_simp [h1]

/-- **The share of the count in rounds** (Theorem C of the note): if a stock is used by the
share `1 − k` every round, `n_t = (1 − k) k^t R`, and `a = γ_h^ζ`, then `V_0` over `K` rounds is
`(1 − k) R geomSum (a k) K`, and for `a k < 1` its limit is the share
`(1 − k)/(1 − γ_h^ζ k)` of what is left. -/
theorem rounds_share {a k R : ℝ} (hak0 : 0 ≤ a * k) (hak1 : a * k < 1) :
    Tendsto (fun K : ℕ => (1 - k) * R * geomSum (a * k) K) atTop
      (nhds ((1 - k) * R * (1 / (1 - a * k)))) :=
  (geomSum_tendsto_inv hak0 hak1).const_mul ((1 - k) * R)


/-- **The share of Theorem C in rounds in the discount factors**: with `a = γ_h^ζ` and
`k = γ_r^(ζ/(ζ+η))` the count with use of the share `1 − k` every round tends to
`(1 − k)/(1 − γ_h^ζ k)` of what is left. -/
theorem rounds_share_gamma {ζ η ωH ωr R : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH)
    (hωr : 0 < ωr) :
    Tendsto (fun K : ℕ => (1 - gammaR ωr ^ (ζ / (ζ + η))) * R *
        geomSum (gammaH ωH ^ ζ * gammaR ωr ^ (ζ / (ζ + η))) K) atTop
      (nhds ((1 - gammaR ωr ^ (ζ / (ζ + η))) * R *
        (1 / (1 - gammaH ωH ^ ζ * gammaR ωr ^ (ζ / (ζ + η)))))) := by
  have hγH0 : 0 < gammaH ωH := Real.exp_pos _
  have hγH1 : gammaH ωH < 1 := by
    rw [gammaH, Real.exp_lt_one_iff]; linarith
  have hγR0 : 0 < gammaR ωr := Real.exp_pos _
  have hγR1 : gammaR ωr < 1 := by
    rw [gammaR, Real.exp_lt_one_iff]; linarith
  have ha0 : 0 ≤ gammaH ωH ^ ζ := (Real.rpow_pos_of_pos hγH0 _).le
  have ha1 : gammaH ωH ^ ζ < 1 := Real.rpow_lt_one hγH0.le hγH1 hζ
  have hexp : 0 < ζ / (ζ + η) := div_pos hζ (by linarith)
  have hk0 : 0 ≤ gammaR ωr ^ (ζ / (ζ + η)) := (Real.rpow_pos_of_pos hγR0 _).le
  have hk1 : gammaR ωr ^ (ζ / (ζ + η)) < 1 := Real.rpow_lt_one hγR0.le hγR1 hexp
  refine rounds_share (mul_nonneg ha0 hk0) ?_
  nlinarith


/-- **Example of Section 7**: with `ζ = η = 2` and `β = 1`, the bits held back are
`(1/2) log₂ (1 + 4 ω_H/ω_r) ≤ 1` exactly if `ω_H/ω_r ≤ 3/4`, and such a ratio exists with
`ω_H/ω_r > 1/2`. -/
theorem example_two_two_one :
    (∀ x : ℝ, 0 ≤ x → ((1 / 2 : ℝ) * Real.logb 2 (1 + 4 * x) ≤ 1 ↔ x ≤ 3 / 4)) ∧
      (∃ x : ℝ, (1 / 2 : ℝ) < x ∧ x ≤ 3 / 4) := by
  constructor
  · intro x hx
    have h := bits_held_iff (ζ := 2) (η := 2) (ωH := x) (ωr := 1) (β := 1)
      (by norm_num) (by norm_num) hx (by norm_num)
    norm_num at h
    exact h
  · exact ⟨5 / 8, by norm_num, by norm_num⟩

/-- **A delay costs a fixed number of bits.** If a stay of length `d` carries the factor
`a = e^(−ζ ω_H d)` in the count and `b` independent bits multiply the count by `2^b`, then a
delay of one stay costs `ζ ω_H d / ln 2` bits: `e^(−ζ ω_H d) * 2^(ζ ω_H d / ln 2) = 1`, and no
other number of bits does. -/
theorem delay_cost_bits {ζ ωH d : ℝ} :
    Real.exp (-(ζ * ωH * d)) * (2 : ℝ) ^ (ζ * ωH * d / Real.log 2) = 1 ∧
      ∀ b : ℝ, Real.exp (-(ζ * ωH * d)) * (2 : ℝ) ^ b = 1 ↔
        b = ζ * ωH * d / Real.log 2 := by
  have hln : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h2b : ∀ b : ℝ, (2 : ℝ) ^ b = Real.exp (Real.log 2 * b) :=
    fun b => Real.rpow_def_of_pos (by norm_num) b
  have hexp : ∀ b : ℝ, Real.exp (-(ζ * ωH * d)) * (2 : ℝ) ^ b = 1 ↔
      Real.log 2 * b = ζ * ωH * d := by
    intro b
    rw [h2b b, ← Real.exp_add, Real.exp_eq_one_iff]
    constructor <;> intro h' <;> linarith
  have hexp' : ∀ b : ℝ, Real.exp (-(ζ * ωH * d)) * (2 : ℝ) ^ b = 1 ↔
      b = ζ * ωH * d / Real.log 2 := by
    intro b
    rw [hexp b, eq_div_iff hln]
    constructor <;> intro h' <;> linarith
  exact ⟨(hexp' (ζ * ωH * d / Real.log 2)).2 rfl, hexp'⟩

end TwoRates

end SafeAgents
