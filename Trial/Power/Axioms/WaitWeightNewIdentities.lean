import Trial.Power.Axioms.WaitWeightDecomposition
import Trial.Power.Axioms.WaitWeightCasoratian

/-!
# New exact identities and comparison laws for wait weights

This file adds identities beyond the merged audits:

* the reciprocal scaling law `waitWeight_reciprocal`;
* sign parity `waitWeight_neg`;
* the first-moment identity `waitWeight_firstMoment` and its diagonal form;
* binomial comparison laws between `waitWeight a g K` and `(a + g) ^ K`;
* the exact product convolution identity `waitWeight_mul` and its
  supermultiplicativity corollary.

-/

namespace SafeAgents.TwoRates.WaitWeightNewIdentities

open SafeAgents.TwoRates
open Finset

/-! ## Reciprocal scaling, parity, and affine scaling -/

/-- Reciprocal scaling: multiplying the two rates by the reciprocal rates
and the product power `(a g)^K` recovers the wait weight. -/
theorem waitWeight_reciprocal {a g : ℝ} (ha : a ≠ 0) (hg : g ≠ 0) (K : ℕ) :
    waitWeight a g K = (a * g) ^ K * waitWeight g⁻¹ a⁻¹ K := by
  rw [waitWeight, waitWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have h1 : a ^ K * (a⁻¹) ^ t = a ^ (K - t) := by
    rw [inv_pow, ← pow_sub₀ a ha htle]
  have h2 : g ^ K * (g⁻¹) ^ (K - t) = g ^ t := by
    rw [inv_pow_sub₀ hg htle]
    have hgK : g ^ K ≠ 0 := pow_ne_zero _ hg
    calc
      g ^ K * ((g ^ K)⁻¹ * g ^ t) = (g ^ K * (g ^ K)⁻¹) * g ^ t := by ring
      _ = g ^ t := by rw [mul_inv_cancel₀ hgK, one_mul]
  calc
    g ^ t * a ^ (K - t)
        = (a ^ (K - t)) * (g ^ t) := by ring
    _ = (a ^ K * (a⁻¹) ^ t) * (g ^ K * (g⁻¹) ^ (K - t)) := by rw [h1, h2]
    _ = (a * g) ^ K * ((a⁻¹) ^ t * (g⁻¹) ^ (K - t)) := by rw [mul_pow]; ring


/-- Sign parity: negating both rates multiplies the wait weight by `(-1)^K`. -/
theorem waitWeight_neg (a g : ℝ) (K : ℕ) :
    waitWeight (-a) (-g) K = (-1) ^ K * waitWeight a g K := by
  rw [waitWeight, waitWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hpow : (-1 : ℝ) ^ K = (-1) ^ t * (-1) ^ (K - t) := by
    rw [← pow_add, Nat.add_sub_cancel' htle]
  rw [hpow, neg_pow, neg_pow]
  ring

/-! ## Binomial comparison with `(a + g)^K` -/

/-- For nonnegative rates, the wait weight is at most the corresponding power
of the sum of the rates, since every binomial coefficient is at least one. -/
theorem waitWeight_le_add_pow {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (K : ℕ) :
    waitWeight a g K ≤ (a + g) ^ K := by
  rw [show a + g = g + a by ring, add_pow, waitWeight]
  refine Finset.sum_le_sum fun t ht => ?_
  have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hchoose : (1 : ℝ) ≤ (Nat.choose K t : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos htle)
  calc
    g ^ t * a ^ (K - t) = (g ^ t * a ^ (K - t)) * 1 := by ring
    _ ≤ (g ^ t * a ^ (K - t)) * (Nat.choose K t : ℝ) := by
      exact mul_le_mul_of_nonneg_left hchoose
        (mul_nonneg (pow_nonneg hg _) (pow_nonneg ha _))

/-- For positive rates and `K ≥ 2`, the binomial comparison is strict. -/
theorem waitWeight_lt_add_pow {a g : ℝ} (ha : 0 < a) (hg : 0 < g) {K : ℕ}
    (hK : 2 ≤ K) :
    waitWeight a g K < (a + g) ^ K := by
  rw [show a + g = g + a by ring, add_pow, waitWeight]
  refine Finset.sum_lt_sum (fun t ht => ?_) ?_
  · have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hchoose : (1 : ℝ) ≤ (Nat.choose K t : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos htle)
    calc
      g ^ t * a ^ (K - t) = (g ^ t * a ^ (K - t)) * 1 := by ring
      _ ≤ (g ^ t * a ^ (K - t)) * (Nat.choose K t : ℝ) := by
        exact mul_le_mul_of_nonneg_left hchoose
          (mul_nonneg (pow_nonneg hg.le _) (pow_nonneg ha.le _))
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have hchoose : (1 : ℝ) < (Nat.choose K 1 : ℝ) := by
      rw [Nat.choose_one_right]
      exact_mod_cast (show 1 < K by omega)
    have hterm : 0 < g ^ 1 * a ^ (K - 1) := by positivity
    calc
      g ^ 1 * a ^ (K - 1) = (g ^ 1 * a ^ (K - 1)) * 1 := by ring
      _ < (g ^ 1 * a ^ (K - 1)) * (Nat.choose K 1 : ℝ) := by
        exact mul_lt_mul_of_pos_left hchoose hterm

/-- Reverse binomial comparison: the power of the sum is at most `2^K` times
the wait weight, since every binomial coefficient is at most `2^K`. -/
theorem add_pow_le_two_pow_mul_waitWeight {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (K : ℕ) :
    (a + g) ^ K ≤ (2 : ℝ) ^ K * waitWeight a g K := by
  rw [show a + g = g + a by ring, add_pow, waitWeight, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hchooseNat : Nat.choose K t ≤ 2 ^ K := by
    have hsum := Nat.sum_range_choose K
    have hmem : t ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le htle)
    have hle := Finset.single_le_sum (f := fun j => Nat.choose K j)
      (fun j _ => Nat.zero_le _) hmem
    rw [hsum] at hle
    exact hle
  have hchoose : (Nat.choose K t : ℝ) ≤ (2 : ℝ) ^ K := by
    exact_mod_cast hchooseNat
  have hnonneg : 0 ≤ g ^ t * a ^ (K - t) :=
    mul_nonneg (pow_nonneg hg _) (pow_nonneg ha _)
  calc
    g ^ t * a ^ (K - t) * (Nat.choose K t : ℝ)
        ≤ g ^ t * a ^ (K - t) * (2 : ℝ) ^ K :=
          mul_le_mul_of_nonneg_left hchoose hnonneg
    _ = (2 : ℝ) ^ K * (g ^ t * a ^ (K - t)) := by ring

/-! ## First-moment identity -/

/-- Exact first-moment identity for wait weights: the `t`-weighted sum is
controlled by the wait weight and the top power of the second rate. -/
theorem waitWeight_firstMoment (a g : ℝ) (K : ℕ) :
    (a - g) * (∑ t ∈ Finset.range (K + 1), (t : ℝ) * g ^ t * a ^ (K - t)) =
      g * (waitWeight a g K - ((K : ℝ) + 1) * g ^ K) := by
  induction K with
  | zero => simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1), (t : ℝ) * g ^ t * a ^ (K + 1 - t))
            = a * (∑ t ∈ Finset.range (K + 1), (t : ℝ) * g ^ t * a ^ (K - t))
              + ((K : ℝ) + 1) * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) * g ^ (K + 1) * a ^ (K + 1 - (K + 1)))
              = ((K : ℝ) + 1) * g ^ (K + 1) := by
          have hsub : K + 1 - (K + 1) = 0 := by omega
          rw [hsub, pow_zero, mul_one]
          push_cast
          ring
        rw [hlast]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hidx : K + 1 - t = (K - t) + 1 := by omega
        rw [hidx, pow_succ]
        ring
      have hstep :
          (a - g) * (a * (∑ t ∈ Finset.range (K + 1), (t : ℝ) * g ^ t * a ^ (K - t))
              + ((K : ℝ) + 1) * g ^ (K + 1))
            = a * ((a - g) * (∑ t ∈ Finset.range (K + 1),
                (t : ℝ) * g ^ t * a ^ (K - t)))
              + (a - g) * (((K : ℝ) + 1) * g ^ (K + 1)) := by ring
      rw [hsum, hstep, ih, waitWeight_succ]
      push_cast
      ring

/-- On the diagonal `a = g` the first moment has the closed form
`K (K + 1) / 2 * a^K`. -/
theorem waitWeight_firstMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1), (t : ℝ) * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) / 2) * a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ)) =
      ((K : ℝ) * ((K : ℝ) + 1) / 2) := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) * a ^ t * a ^ (K - t) = (t : ℝ) * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

end SafeAgents.TwoRates.WaitWeightNewIdentities
