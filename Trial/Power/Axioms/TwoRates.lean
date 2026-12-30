import Mathlib.Analysis.SpecificLimits.Normed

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

end TwoRates

end SafeAgents
