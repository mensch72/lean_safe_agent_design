import Trial.Power.Axioms.WaitWeightTwelfthMomentAndThirdBinomialIndexMoments

/-!
# Thirteenth wait-weight moment and fourth index-weighted binomial moments

This file extends the merged wait-weight moment development beyond the
twelfth moment and the third index-weighted binomial transforms.

* `waitWeightThirteenthQ`: the explicit polynomial multiplying
  `g ^ (K + 1) * (K + 1)` in the thirteenth-moment identity;
* `waitWeight_thirteenthMoment` and `waitWeight_thirteenthMoment_diag`: the exact
  thirteenth-moment identity for arbitrary real rates and its diagonal
  Faulhaber closed form;
* all-order division-free binomial transforms weighted by the fourth power of the
  index, for a single wait-weight sequence and for cross-convolutions of two
  independent rate pairs, with their `x = 1` specialisations.

All identities are division-free and hold for arbitrary real rates and every
horizon `K`.
-/

namespace SafeAgents.TwoRates.WaitWeightThirteenthMomentAndFourthBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits

/-! ## Thirteenth moment -/

/-- The polynomial `Q` in the thirteenth-moment identity. -/
noncomputable def waitWeightThirteenthQ (a g : ℝ) (K : ℕ) : ℝ :=
  (a^12 + 8178 * a^11 * g + 1479726 * a^10 * g^2 + 45533450 * a^9 * g^3 + 423281535 * a^8 * g^4 + 1505621508 * a^7 * g^5 + 2275172004 * a^6 * g^6 + 1505621508 * a^5 * g^7 + 423281535 * a^4 * g^8 + 45533450 * a^3 * g^9 + 1479726 * a^2 * g^10 + 8178 * a * g^11 + g^12)
  + (K : ℝ) * (a - g) * (12 * a^11 + 44913 * a^10 * g + 4782710 * a^9 * g^2 + 91689165 * a^8 * g^3 + 530547792 * a^7 * g^4 + 1137586002 * a^6 * g^5 + 975073716 * a^5 * g^6 + 331592370 * a^4 * g^7 + 40750740 * a^3 * g^8 + 1434813 * a^2 * g^9 + 8166 * a * g^10 + g^11)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (66 * a^10 + 113961 * a^9 * g + 7236937 * a^8 * g^2 + 87419836 * a^7 * g^3 + 316444936 * a^6 * g^4 + 405350278 * a^5 * g^5 + 189849454 * a^4 * g^6 + 30129148 * a^3 * g^7 + 1284094 * a^2 * g^8 + 8089 * a * g^9 + g^10)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (220 * a^9 + 175977 * a^8 * g + 6621280 * a^7 * g^2 + 49386356 * a^6 * g^3 + 107702664 * a^5 * g^4 + 77113630 * a^4 * g^5 + 17449088 * a^3 * g^6 + 1002180 * a^2 * g^7 + 7804 * a * g^8 + g^9)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (495 * a^8 + 183448 * a^7 * g + 4006888 * a^6 * g^2 + 17707842 * a^5 * g^3 + 21681028 * a^4 * g^4 + 7654708 * a^3 * g^5 + 650340 * a^2 * g^6 + 7090 * a * g^7 + g^8)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (792 * a^7 + 135233 * a^6 * g + 1653436 * a^5 * g^2 + 4047247 * a^4 * g^3 + 2467872 * a^3 * g^4 + 338255 * a^2 * g^5 + 5804 * a * g^6 + g^7)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (924 * a^6 + 71611 * a^5 * g + 461931 * a^4 * g^2 + 560540 * a^3 * g^3 + 136424 * a^2 * g^4 + 4089 * a * g^5 + g^6)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (792 * a^5 + 26993 * a^4 * g + 83294 * a^3 * g^2 + 40986 * a^2 * g^3 + 2374 * a * g^4 + g^5)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (495 * a^4 + 6964 * a^3 * g + 8612 * a^2 * g^2 + 1088 * a * g^3 + g^4)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (220 * a^3 + 1121 * a^2 * g + 374 * a * g^2 + g^3)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (66 * a^2 + 89 * a * g + g^2)
  + (K : ℝ) ^ 11 * (a - g) ^ 11 * (12 * a + g)
  + (K : ℝ) ^ 12 * (a - g) ^ 12

set_option maxHeartbeats 40000000 in
/-- Recursion satisfied by the thirteenth-moment correction polynomial `Q`. -/
theorem waitWeightThirteenthQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightThirteenthQ a g (K + 1) =
      g * (a^12 + 8178 * a^11 * g + 1479726 * a^10 * g^2 + 45533450 * a^9 * g^3 + 423281535 * a^8 * g^4 + 1505621508 * a^7 * g^5 + 2275172004 * a^6 * g^6 + 1505621508 * a^5 * g^7 + 423281535 * a^4 * g^8 + 45533450 * a^3 * g^9 + 1479726 * a^2 * g^10 + 8178 * a * g^11 + g^12) +
        a * ((K : ℝ) + 1) * waitWeightThirteenthQ a g K -
          (a - g) ^ 13 * ((K : ℝ) + 1) ^ 13 := by
  simp only [waitWeightThirteenthQ]
  push_cast
  ring

set_option maxHeartbeats 80000000 in
/-- The exact thirteenth-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_thirteenthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 13 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 13 * g ^ t * a ^ (K - t)) =
      g * (a^12 + 8178 * a^11 * g + 1479726 * a^10 * g^2 + 45533450 * a^9 * g^3 + 423281535 * a^8 * g^4 + 1505621508 * a^7 * g^5 + 2275172004 * a^6 * g^6 + 1505621508 * a^5 * g^7 + 423281535 * a^4 * g^8 + 45533450 * a^3 * g^9 + 1479726 * a^2 * g^10 + 8178 * a * g^11 + g^12) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightThirteenthQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightThirteenthQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 13 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 13 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 13 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 13 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 13 * g ^ (K + 1) := by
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
      rw [hsum, mul_add]
      have hmul :
          (a - g) ^ 13 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 13 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 13 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 13 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightThirteenthQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightThirteenthQ a g (K + 1) =
          g ^ (K + 1) * (g * (a^12 + 8178 * a^11 * g + 1479726 * a^10 * g^2 + 45533450 * a^9 * g^3 + 423281535 * a^8 * g^4 + 1505621508 * a^7 * g^5 + 2275172004 * a^6 * g^6 + 1505621508 * a^5 * g^7 + 423281535 * a^4 * g^8 + 45533450 * a^3 * g^9 + 1479726 * a^2 * g^10 + 8178 * a * g^11 + g^12)) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightThirteenthQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 13 * ((K : ℝ) + 1) ^ 13) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightThirteenthQ a g (K + 1)
              = g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                  waitWeightThirteenthQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * (a^12 + 8178 * a^11 * g + 1479726 * a^10 * g^2 + 45533450 * a^9 * g^3 + 423281535 * a^8 * g^4 + 1505621508 * a^7 * g^5 + 2275172004 * a^6 * g^6 + 1505621508 * a^5 * g^7 + 423281535 * a^4 * g^8 + 45533450 * a^3 * g^9 + 1479726 * a^2 * g^10 + 8178 * a * g^11 + g^12) +
                a * ((K : ℝ) + 1) * waitWeightThirteenthQ a g K -
                  (a - g) ^ 13 * ((K : ℝ) + 1) ^ 13) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 8000000 in
/-- On the diagonal `a = g`, the thirteenth moment is the classical sum of
thirteenth powers times `a ^ K`. -/
theorem waitWeight_thirteenthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 13 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (30 * (K : ℝ) ^ 10 + 150 * (K : ℝ) ^ 9 + 125 * (K : ℝ) ^ 8 -
            400 * (K : ℝ) ^ 7 - 326 * (K : ℝ) ^ 6 + 1052 * (K : ℝ) ^ 5 +
            367 * (K : ℝ) ^ 4 - 1786 * (K : ℝ) ^ 3 + 202 * (K : ℝ) ^ 2 +
            1382 * (K : ℝ) - 691) / 420) * a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 13) =
        (K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (30 * (K : ℝ) ^ 10 + 150 * (K : ℝ) ^ 9 + 125 * (K : ℝ) ^ 8 -
            400 * (K : ℝ) ^ 7 - 326 * (K : ℝ) ^ 6 + 1052 * (K : ℝ) ^ 5 +
            367 * (K : ℝ) ^ 4 - 1786 * (K : ℝ) ^ 3 + 202 * (K : ℝ) ^ 2 +
            1382 * (K : ℝ) - 691) / 420 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 13 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 13 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]


/-! ## Fourth index-weighted binomial generating identities -/

/-- The first index-weighted geometric binomial sum in the fourth index moment. -/
private theorem binomial_fourth_first_index_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) * x ^ k *
        A ^ k * B ^ (K + 4 - k)) =
      ((K : ℝ) + 4) * (A * x) * (B + A * x) ^ (K + 3) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 4) 0 : ℝ) * ((0 : ℕ) : ℝ) * x ^ 0 *
        A ^ 0 * B ^ (K + 4 - 0) = 0 := by simp
  rw [hzero, add_zero]
  have hterm : ∀ j ∈ Finset.range (K + 4),
      (Nat.choose (K + 4) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) *
          x ^ (j + 1) * A ^ (j + 1) * B ^ (K + 4 - (j + 1)) =
        ((K : ℝ) + 4) * (A * x) *
          ((Nat.choose (K + 3) j : ℝ) * (A * x) ^ j * B ^ (K + 3 - j)) := by
    intro j hj
    have hjK : j ≤ K + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose :
        (Nat.choose (K + 4) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((K : ℝ) + 4) * (Nat.choose (K + 3) j : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (K + 3) j
      exact_mod_cast h.symm
    have hsub : K + 4 - (j + 1) = K + 3 - j := by omega
    rw [hsub, hchoose, pow_succ x j, pow_succ A j, mul_pow A x j]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ j ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) j : ℝ) * (A * x) ^ j * B ^ (K + 3 - j)) =
        (B + A * x) ^ (K + 3) := by
    have hadd := add_pow (A * x) B (K + 3)
    calc
      (∑ j ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) j : ℝ) * (A * x) ^ j * B ^ (K + 3 - j)) =
          ∑ j ∈ Finset.range (K + 4),
            (A * x) ^ j * B ^ (K + 3 - j) * (Nat.choose (K + 3) j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = (A * x + B) ^ (K + 3) := by rw [← hadd]
      _ = (B + A * x) ^ (K + 3) := by rw [add_comm (A * x) B]
  calc
    (∑ j ∈ Finset.range (K + 4),
        ((K : ℝ) + 4) * (A * x) *
          ((Nat.choose (K + 3) j : ℝ) * (A * x) ^ j * B ^ (K + 3 - j))) =
        ((K : ℝ) + 4) * (A * x) *
          ∑ j ∈ Finset.range (K + 4),
            ((Nat.choose (K + 3) j : ℝ) * (A * x) ^ j * B ^ (K + 3 - j)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 4) * (A * x) * (B + A * x) ^ (K + 3) := by rw [hbin]

/-- The falling-factorial part `k (k - 1)` of the fourth index moment. -/
private theorem binomial_fourth_falling_two_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
        x ^ k * A ^ k * B ^ (K + 4 - k)) =
      ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 2 *
        (B + A * x) ^ (K + 2) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 4) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
        x ^ 0 * A ^ 0 * B ^ (K + 4 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 4) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) *
        (((0 + 1 : ℕ) : ℝ) - 1) * x ^ (0 + 1) * A ^ (0 + 1) *
        B ^ (K + 4 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  have hterm : ∀ j ∈ Finset.range (K + 3),
      (Nat.choose (K + 4) (j + 1 + 1) : ℝ) *
          ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) *
          x ^ (j + 1 + 1) * A ^ (j + 1 + 1) *
          B ^ (K + 4 - (j + 1 + 1)) =
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 2 *
          ((Nat.choose (K + 2) j : ℝ) * (A * x) ^ j * B ^ (K + 2 - j)) := by
    intro j hj
    have hjK : j ≤ K + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat :
        Nat.choose (K + 4) (j + 1 + 1) * (j + 1 + 1) * (j + 1) =
          (K + 4) * (K + 3) * Nat.choose (K + 2) j := by
      have h₁ := Nat.add_one_mul_choose_eq (K + 3) (j + 1)
      have h₂ := Nat.add_one_mul_choose_eq (K + 2) j
      calc
        Nat.choose (K + 4) (j + 1 + 1) * (j + 1 + 1) * (j + 1) =
            ((K + 4) * Nat.choose (K + 3) (j + 1)) * (j + 1) := by rw [← h₁]
        _ = (K + 4) * (Nat.choose (K + 3) (j + 1) * (j + 1)) := by ring
        _ = (K + 4) * ((K + 3) * Nat.choose (K + 2) j) := by rw [← h₂]
        _ = (K + 4) * (K + 3) * Nat.choose (K + 2) j := by ring
    have hcast :
        (((j + 1 + 1 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 4) (j + 1 + 1) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) *
            (((j + 1 + 1 : ℕ) : ℝ) - 1) =
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * (Nat.choose (K + 2) j : ℝ) := by
      rw [hcast]
      exact_mod_cast hnat
    have hsub : K + 4 - (j + 1 + 1) = K + 2 - j := by omega
    rw [hsub, hchoose]
    rw [show j + 1 + 1 = j + 2 by omega, pow_add x j 2,
      pow_add A j 2, mul_pow A x j]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ j ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) j : ℝ) * (A * x) ^ j * B ^ (K + 2 - j)) =
        (B + A * x) ^ (K + 2) := by
    have hadd := add_pow (A * x) B (K + 2)
    calc
      (∑ j ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) j : ℝ) * (A * x) ^ j * B ^ (K + 2 - j)) =
          ∑ j ∈ Finset.range (K + 3),
            (A * x) ^ j * B ^ (K + 2 - j) * (Nat.choose (K + 2) j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = (A * x + B) ^ (K + 2) := by rw [← hadd]
      _ = (B + A * x) ^ (K + 2) := by rw [add_comm (A * x) B]
  calc
    (∑ j ∈ Finset.range (K + 3),
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 2 *
          ((Nat.choose (K + 2) j : ℝ) * (A * x) ^ j * B ^ (K + 2 - j))) =
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 2 *
          ∑ j ∈ Finset.range (K + 3),
            ((Nat.choose (K + 2) j : ℝ) * (A * x) ^ j * B ^ (K + 2 - j)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 2 *
        (B + A * x) ^ (K + 2) := by rw [hbin]

/-- The falling-factorial part `k (k - 1) (k - 2)` of the fourth index moment. -/
private theorem binomial_fourth_falling_three_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) *
        x ^ k * A ^ k * B ^ (K + 4 - k)) =
      ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 3 *
        (B + A * x) ^ (K + 1) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 4) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
        (((0 : ℕ) : ℝ) - 2) * x ^ 0 * A ^ 0 * B ^ (K + 4 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 4) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) *
        (((0 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 : ℕ) : ℝ) - 2) *
        x ^ (0 + 1) * A ^ (0 + 1) * B ^ (K + 4 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  rw [Finset.sum_range_succ']
  have htwo :
      (Nat.choose (K + 4) (0 + 1 + 1) : ℝ) * ((0 + 1 + 1 : ℕ) : ℝ) *
        (((0 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 : ℕ) : ℝ) - 2) *
        x ^ (0 + 1 + 1) * A ^ (0 + 1 + 1) *
        B ^ (K + 4 - (0 + 1 + 1)) = 0 := by norm_num
  rw [htwo, add_zero]
  have hterm : ∀ j ∈ Finset.range (K + 2),
      (Nat.choose (K + 4) (j + 1 + 1 + 1) : ℝ) *
          ((j + 1 + 1 + 1 : ℕ) : ℝ) *
          (((j + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
          (((j + 1 + 1 + 1 : ℕ) : ℝ) - 2) *
          x ^ (j + 1 + 1 + 1) * A ^ (j + 1 + 1 + 1) *
          B ^ (K + 4 - (j + 1 + 1 + 1)) =
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 3 *
          ((Nat.choose (K + 1) j : ℝ) * (A * x) ^ j * B ^ (K + 1 - j)) := by
    intro j hj
    have hjK : j ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat :
        Nat.choose (K + 4) (j + 1 + 1 + 1) * (j + 1 + 1 + 1) *
            (j + 1 + 1) * (j + 1) =
          (K + 4) * (K + 3) * (K + 2) * Nat.choose (K + 1) j := by
      have h₁ := Nat.add_one_mul_choose_eq (K + 3) (j + 1 + 1)
      have h₂ := Nat.add_one_mul_choose_eq (K + 2) (j + 1)
      have h₃ := Nat.add_one_mul_choose_eq (K + 1) j
      calc
        Nat.choose (K + 4) (j + 1 + 1 + 1) * (j + 1 + 1 + 1) *
            (j + 1 + 1) * (j + 1) =
            ((K + 4) * Nat.choose (K + 3) (j + 1 + 1)) *
              (j + 1 + 1) * (j + 1) := by rw [← h₁]
        _ = (K + 4) * (Nat.choose (K + 3) (j + 1 + 1) *
              (j + 1 + 1)) * (j + 1) := by ring
        _ = (K + 4) * ((K + 3) * Nat.choose (K + 2) (j + 1)) * (j + 1) := by
              rw [← h₂]
        _ = (K + 4) * (K + 3) * (Nat.choose (K + 2) (j + 1) * (j + 1)) := by ring
        _ = (K + 4) * (K + 3) * ((K + 2) * Nat.choose (K + 1) j) := by rw [← h₃]
        _ = (K + 4) * (K + 3) * (K + 2) * Nat.choose (K + 1) j := by ring
    have hcast1 :
        (((j + 1 + 1 + 1 : ℕ) : ℝ) - 1) = ((j + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hcast2 :
        (((j + 1 + 1 + 1 : ℕ) : ℝ) - 2) = ((j + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 4) (j + 1 + 1 + 1) : ℝ) *
            ((j + 1 + 1 + 1 : ℕ) : ℝ) *
            (((j + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
            (((j + 1 + 1 + 1 : ℕ) : ℝ) - 2) =
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) *
            (Nat.choose (K + 1) j : ℝ) := by
      rw [hcast1, hcast2]
      exact_mod_cast hnat
    have hsub : K + 4 - (j + 1 + 1 + 1) = K + 1 - j := by omega
    rw [hsub, hchoose]
    rw [show j + 1 + 1 + 1 = j + 3 by omega, pow_add x j 3,
      pow_add A j 3, mul_pow A x j]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ j ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) j : ℝ) * (A * x) ^ j * B ^ (K + 1 - j)) =
        (B + A * x) ^ (K + 1) := by
    have hadd := add_pow (A * x) B (K + 1)
    calc
      (∑ j ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) j : ℝ) * (A * x) ^ j * B ^ (K + 1 - j)) =
          ∑ j ∈ Finset.range (K + 2),
            (A * x) ^ j * B ^ (K + 1 - j) * (Nat.choose (K + 1) j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = (A * x + B) ^ (K + 1) := by rw [← hadd]
      _ = (B + A * x) ^ (K + 1) := by rw [add_comm (A * x) B]
  calc
    (∑ j ∈ Finset.range (K + 2),
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 3 *
          ((Nat.choose (K + 1) j : ℝ) * (A * x) ^ j * B ^ (K + 1 - j))) =
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 3 *
          ∑ j ∈ Finset.range (K + 2),
            ((Nat.choose (K + 1) j : ℝ) * (A * x) ^ j * B ^ (K + 1 - j)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 3 *
        (B + A * x) ^ (K + 1) := by rw [hbin]

/-- The falling-factorial part `k (k - 1) (k - 2) (k - 3)` of the fourth index moment. -/
private theorem binomial_fourth_falling_four_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
        ((k : ℝ) - 2) * ((k : ℝ) - 3) *
        x ^ k * A ^ k * B ^ (K + 4 - k)) =
      ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
        (A * x) ^ 4 * (B + A * x) ^ K := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 4) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
        (((0 : ℕ) : ℝ) - 2) * (((0 : ℕ) : ℝ) - 3) *
        x ^ 0 * A ^ 0 * B ^ (K + 4 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 4) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) *
        (((0 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 : ℕ) : ℝ) - 2) *
        (((0 + 1 : ℕ) : ℝ) - 3) * x ^ (0 + 1) * A ^ (0 + 1) *
        B ^ (K + 4 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  rw [Finset.sum_range_succ']
  have htwo :
      (Nat.choose (K + 4) (0 + 1 + 1) : ℝ) * ((0 + 1 + 1 : ℕ) : ℝ) *
        (((0 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 : ℕ) : ℝ) - 2) *
        (((0 + 1 + 1 : ℕ) : ℝ) - 3) * x ^ (0 + 1 + 1) * A ^ (0 + 1 + 1) *
        B ^ (K + 4 - (0 + 1 + 1)) = 0 := by norm_num
  rw [htwo, add_zero]
  rw [Finset.sum_range_succ']
  have hthree :
      (Nat.choose (K + 4) (0 + 1 + 1 + 1) : ℝ) *
        ((0 + 1 + 1 + 1 : ℕ) : ℝ) *
        (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
        (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 2) *
        (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 3) *
        x ^ (0 + 1 + 1 + 1) * A ^ (0 + 1 + 1 + 1) *
        B ^ (K + 4 - (0 + 1 + 1 + 1)) = 0 := by norm_num
  rw [hthree, add_zero]
  have hterm : ∀ j ∈ Finset.range (K + 1),
      (Nat.choose (K + 4) (j + 1 + 1 + 1 + 1) : ℝ) *
          ((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) *
          (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
          (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) *
          (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) *
          x ^ (j + 1 + 1 + 1 + 1) * A ^ (j + 1 + 1 + 1 + 1) *
          B ^ (K + 4 - (j + 1 + 1 + 1 + 1)) =
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
          (A * x) ^ 4 *
          ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat :
        Nat.choose (K + 4) (j + 1 + 1 + 1 + 1) * (j + 1 + 1 + 1 + 1) *
            (j + 1 + 1 + 1) * (j + 1 + 1) * (j + 1) =
          (K + 4) * (K + 3) * (K + 2) * (K + 1) * Nat.choose K j := by
      have h₁ := Nat.add_one_mul_choose_eq (K + 3) (j + 1 + 1 + 1)
      have h₂ := Nat.add_one_mul_choose_eq (K + 2) (j + 1 + 1)
      have h₃ := Nat.add_one_mul_choose_eq (K + 1) (j + 1)
      have h₄ := Nat.add_one_mul_choose_eq K j
      calc
        Nat.choose (K + 4) (j + 1 + 1 + 1 + 1) * (j + 1 + 1 + 1 + 1) *
            (j + 1 + 1 + 1) * (j + 1 + 1) * (j + 1) =
            ((K + 4) * Nat.choose (K + 3) (j + 1 + 1 + 1)) *
              (j + 1 + 1 + 1) * (j + 1 + 1) * (j + 1) := by rw [← h₁]
        _ = (K + 4) * (Nat.choose (K + 3) (j + 1 + 1 + 1) *
              (j + 1 + 1 + 1)) * (j + 1 + 1) * (j + 1) := by ring
        _ = (K + 4) * ((K + 3) * Nat.choose (K + 2) (j + 1 + 1)) *
              (j + 1 + 1) * (j + 1) := by rw [← h₂]
        _ = (K + 4) * (K + 3) * (Nat.choose (K + 2) (j + 1 + 1) *
              (j + 1 + 1)) * (j + 1) := by ring
        _ = (K + 4) * (K + 3) * ((K + 2) * Nat.choose (K + 1) (j + 1)) *
              (j + 1) := by rw [← h₃]
        _ = (K + 4) * (K + 3) * (K + 2) *
              (Nat.choose (K + 1) (j + 1) * (j + 1)) := by ring
        _ = (K + 4) * (K + 3) * (K + 2) * ((K + 1) * Nat.choose K j) := by
              rw [← h₄]
        _ = (K + 4) * (K + 3) * (K + 2) * (K + 1) * Nat.choose K j := by ring
    have hcast1 :
        (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) =
          ((j + 1 + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 :
        (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) =
          ((j + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast3 :
        (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) =
          ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hchoose :
        (Nat.choose (K + 4) (j + 1 + 1 + 1 + 1) : ℝ) *
            ((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) *
            (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
            (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) *
            (((j + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) =
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            (Nat.choose K j : ℝ) := by
      rw [hcast1, hcast2, hcast3]
      exact_mod_cast hnat
    have hsub : K + 4 - (j + 1 + 1 + 1 + 1) = K - j := by omega
    rw [hsub, hchoose]
    rw [show j + 1 + 1 + 1 + 1 = j + 4 by omega, pow_add x j 4,
      pow_add A j 4, mul_pow A x j]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ j ∈ Finset.range (K + 1),
          (Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) =
        (B + A * x) ^ K := by
    have hadd := add_pow (A * x) B K
    calc
      (∑ j ∈ Finset.range (K + 1),
          (Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) =
          ∑ j ∈ Finset.range (K + 1),
            (A * x) ^ j * B ^ (K - j) * (Nat.choose K j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = (A * x + B) ^ K := by rw [← hadd]
      _ = (B + A * x) ^ K := by rw [add_comm (A * x) B]
  calc
    (∑ j ∈ Finset.range (K + 1),
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
          (A * x) ^ 4 *
          ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j))) =
        ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
          (A * x) ^ 4 *
          ∑ j ∈ Finset.range (K + 1),
            ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
        (A * x) ^ 4 * (B + A * x) ^ K := by rw [hbin]

/-- The fourth index-weighted geometric binomial sum. -/
private theorem binomial_fourth_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
        A ^ k * B ^ (K + 4 - k)) =
      ((K : ℝ) + 4) *
        (((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 4 *
            (B + A * x) ^ K +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 3 *
            (B + A * x) ^ (K + 1) +
          7 * ((K : ℝ) + 3) * (A * x) ^ 2 * (B + A * x) ^ (K + 2) +
          (A * x) * (B + A * x) ^ (K + 3)) := by
  calc
    (∑ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
        A ^ k * B ^ (K + 4 - k)) =
        (∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
            ((k : ℝ) - 2) * ((k : ℝ) - 3) *
            x ^ k * A ^ k * B ^ (K + 4 - k)) +
        6 * (∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
            ((k : ℝ) - 2) * x ^ k * A ^ k * B ^ (K + 4 - k)) +
        7 * (∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
            x ^ k * A ^ k * B ^ (K + 4 - k)) +
        (∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) * x ^ k *
            A ^ k * B ^ (K + 4 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
          (A * x) ^ 4 * (B + A * x) ^ K +
        6 * (((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) *
          (A * x) ^ 3 * (B + A * x) ^ (K + 1)) +
        7 * (((K : ℝ) + 4) * ((K : ℝ) + 3) *
          (A * x) ^ 2 * (B + A * x) ^ (K + 2)) +
        ((K : ℝ) + 4) * (A * x) * (B + A * x) ^ (K + 3) := by
      rw [binomial_fourth_falling_four_pow_sum,
        binomial_fourth_falling_three_pow_sum,
        binomial_fourth_falling_two_pow_sum,
        binomial_fourth_first_index_pow_sum]
    _ = ((K : ℝ) + 4) *
        (((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 4 *
            (B + A * x) ^ K +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 3 *
            (B + A * x) ^ (K + 1) +
          7 * ((K : ℝ) + 3) * (A * x) ^ 2 * (B + A * x) ^ (K + 2) +
          (A * x) * (B + A * x) ^ (K + 3)) := by ring

/-- Fourth index-weighted binomial sum with an extra shifted power on both
rates. -/
private theorem binomial_fourth_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
        A ^ (k + 1) * B ^ (K + 4 - k + 1)) =
      ((K : ℝ) + 4) *
        (A ^ 2 * B * x * (B + A * x) ^ (K + 3) +
          7 * ((K : ℝ) + 3) * A ^ 3 * B * x ^ 2 * (B + A * x) ^ (K + 2) +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * A ^ 4 * B * x ^ 3 *
            (B + A * x) ^ (K + 1) +
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * A ^ 5 * B * x ^ 4 *
            (B + A * x) ^ K) := by
  have hfac : ∀ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
          A ^ (k + 1) * B ^ (K + 4 - k + 1) =
        A * B * ((Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
          A ^ k * B ^ (K + 4 - k)) := by
    intro k hk
    have hk' : k ≤ K + 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 4 - k + 1 = (K + 4 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 4 - k)]
    ring
  calc
    (∑ k ∈ Finset.range (K + 5),
        (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
          A ^ (k + 1) * B ^ (K + 4 - k + 1)) =
        ∑ k ∈ Finset.range (K + 5),
          A * B * ((Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            A ^ k * B ^ (K + 4 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 5),
          ((Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            A ^ k * B ^ (K + 4 - k)) := by
      rw [Finset.mul_sum]
    _ = A * B * (((K : ℝ) + 4) *
        (((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 4 *
            (B + A * x) ^ K +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 3 *
            (B + A * x) ^ (K + 1) +
          7 * ((K : ℝ) + 3) * (A * x) ^ 2 * (B + A * x) ^ (K + 2) +
          (A * x) * (B + A * x) ^ (K + 3))) := by
      rw [binomial_fourth_pow_sum]
    _ = ((K : ℝ) + 4) *
        (A ^ 2 * B * x * (B + A * x) ^ (K + 3) +
          7 * ((K : ℝ) + 3) * A ^ 3 * B * x ^ 2 * (B + A * x) ^ (K + 2) +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * A ^ 4 * B * x ^ 3 *
            (B + A * x) ^ (K + 1) +
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * A ^ 5 * B * x ^ 4 *
            (B + A * x) ^ K) := by ring

/-- All-order fourth index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_quartic_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            waitWeight a g k) =
      ((K : ℝ) + 4) *
        (a ^ 2 * x * (1 + a * x) ^ (K + 3) +
          7 * ((K : ℝ) + 3) * a ^ 3 * x ^ 2 * (1 + a * x) ^ (K + 2) +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 4 * x ^ 3 *
            (1 + a * x) ^ (K + 1) +
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 5 * x ^ 4 *
            (1 + a * x) ^ K -
          g ^ 2 * x * (1 + g * x) ^ (K + 3) -
          7 * ((K : ℝ) + 3) * g ^ 3 * x ^ 2 * (1 + g * x) ^ (K + 2) -
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 4 * x ^ 3 *
            (1 + g * x) ^ (K + 1) -
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 5 * x ^ 4 *
            (1 + g * x) ^ K) := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 5),
            (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_fourth_mul_pow_sum a 1 x K
  have hg := binomial_fourth_mul_pow_sum g 1 x K
  have ha' :
      (∑ k ∈ Finset.range (K + 5),
        (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
          a ^ (k + 1) * 1 ^ (K + 4 - k + 1)) =
        ∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            a ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hg' :
      (∑ k ∈ Finset.range (K + 5),
        (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
          g ^ (k + 1) * 1 ^ (K + 4 - k + 1)) =
        ∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            g ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [← ha', ha, ← hg', hg]
  ring

/-- Value of the fourth index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_quartic_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 *
            waitWeight a g k) =
      ((K : ℝ) + 4) *
        (a ^ 2 * (1 + a) ^ (K + 3) +
          7 * ((K : ℝ) + 3) * a ^ 3 * (1 + a) ^ (K + 2) +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 4 * (1 + a) ^ (K + 1) +
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 5 * (1 + a) ^ K -
          g ^ 2 * (1 + g) ^ (K + 3) -
          7 * ((K : ℝ) + 3) * g ^ 3 * (1 + g) ^ (K + 2) -
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 4 * (1 + g) ^ (K + 1) -
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 5 * (1 + g) ^ K) := by
  have h := waitWeight_binomial_quartic_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h


/-- All-order fourth index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_quartic_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 4 - k)) =
      ((K : ℝ) + 4) *
        (a ^ 2 * b * x * (b + a * x) ^ (K + 3) +
          7 * ((K : ℝ) + 3) * a ^ 3 * b * x ^ 2 * (b + a * x) ^ (K + 2) +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 4 * b * x ^ 3 *
            (b + a * x) ^ (K + 1) +
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 5 * b * x ^ 4 *
            (b + a * x) ^ K -
          a ^ 2 * h * x * (h + a * x) ^ (K + 3) -
          7 * ((K : ℝ) + 3) * a ^ 3 * h * x ^ 2 * (h + a * x) ^ (K + 2) -
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 4 * h * x ^ 3 *
            (h + a * x) ^ (K + 1) -
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 5 * h * x ^ 4 *
            (h + a * x) ^ K -
          g ^ 2 * b * x * (b + g * x) ^ (K + 3) -
          7 * ((K : ℝ) + 3) * g ^ 3 * b * x ^ 2 * (b + g * x) ^ (K + 2) -
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 4 * b * x ^ 3 *
            (b + g * x) ^ (K + 1) -
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 5 * b * x ^ 4 *
            (b + g * x) ^ K +
          g ^ 2 * h * x * (h + g * x) ^ (K + 3) +
          7 * ((K : ℝ) + 3) * g ^ 3 * h * x ^ 2 * (h + g * x) ^ (K + 2) +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 4 * h * x ^ 3 *
            (h + g * x) ^ (K + 1) +
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 5 * h * x ^ 4 *
            (h + g * x) ^ K) := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 5),
            (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 4 - k)) =
        ∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 4 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 5),
      (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 4 - k)) =
        (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            a ^ (k + 1) * b ^ (K + 4 - k + 1) -
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            a ^ (k + 1) * h ^ (K + 4 - k + 1) -
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            g ^ (k + 1) * b ^ (K + 4 - k + 1) +
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 * x ^ k *
            g ^ (k + 1) * h ^ (K + 4 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 4 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_fourth_mul_pow_sum a b x K,
    binomial_fourth_mul_pow_sum a h x K,
    binomial_fourth_mul_pow_sum g b x K,
    binomial_fourth_mul_pow_sum g h x K]
  ring

/-- Value of the fourth index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_quartic_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) k : ℝ) * (k : ℝ) ^ 4 *
            waitWeight a g k * waitWeight b h (K + 4 - k)) =
      ((K : ℝ) + 4) *
        (a ^ 2 * b * (b + a) ^ (K + 3) +
          7 * ((K : ℝ) + 3) * a ^ 3 * b * (b + a) ^ (K + 2) +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 4 * b * (b + a) ^ (K + 1) +
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 5 * b * (b + a) ^ K -
          a ^ 2 * h * (h + a) ^ (K + 3) -
          7 * ((K : ℝ) + 3) * a ^ 3 * h * (h + a) ^ (K + 2) -
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 4 * h * (h + a) ^ (K + 1) -
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 5 * h * (h + a) ^ K -
          g ^ 2 * b * (b + g) ^ (K + 3) -
          7 * ((K : ℝ) + 3) * g ^ 3 * b * (b + g) ^ (K + 2) -
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 4 * b * (b + g) ^ (K + 1) -
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 5 * b * (b + g) ^ K +
          g ^ 2 * h * (h + g) ^ (K + 3) +
          7 * ((K : ℝ) + 3) * g ^ 3 * h * (h + g) ^ (K + 2) +
          6 * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 4 * h * (h + g) ^ (K + 1) +
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 5 * h * (h + g) ^ K) := by
  have h := waitWeight_binomial_cross_quartic_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightThirteenthMomentAndFourthBinomialIndexMoments
