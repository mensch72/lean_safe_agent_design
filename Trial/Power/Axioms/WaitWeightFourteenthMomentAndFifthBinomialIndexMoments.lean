import Trial.Power.Axioms.WaitWeightThirteenthMomentAndFourthBinomialIndexMoments

/-!
# Fourteenth wait-weight moment and fifth index-weighted binomial moments

This file extends the merged wait-weight moment development beyond the
thirteenth moment and the fourth index-weighted binomial transforms.

* `waitWeightFourteenthQ`: the explicit polynomial multiplying
  `g ^ (K + 1) * (K + 1)` in the fourteenth-moment identity;
* `waitWeight_fourteenthMoment` and `waitWeight_fourteenthMoment_diag`: the exact
  fourteenth-moment identity for arbitrary real rates and its diagonal
  Faulhaber closed form;
* all-order division-free binomial transforms weighted by the fifth power of the
  index, for a single wait-weight sequence and for cross-convolutions of two
  independent rate pairs, with their `x = 1` specialisations.

All identities are division-free and hold for arbitrary real rates and every
horizon `K`.
-/

namespace SafeAgents.TwoRates.WaitWeightFourteenthMomentAndFifthBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits


/-! ## Fourteenth moment -/

set_option maxHeartbeats 400000000 in
/-- The polynomial `Q` in the fourteenth-moment identity. -/
noncomputable def waitWeightFourteenthQ (a g : ℝ) (K : ℕ) : ℝ :=
  (a^13 + 16369 * a^12 * g + 4537314 * a^11 * g^2 + 198410786 * a^10 * g^3 + 2571742175 * a^9 * g^4 + 12843262863 * a^8 * g^5 + 27971176092 * a^7 * g^6 + 27971176092 * a^6 * g^7 + 12843262863 * a^5 * g^8 + 2571742175 * a^4 * g^9 + 198410786 * a^3 * g^10 + 4537314 * a^2 * g^11 + 16369 * a * g^12 + g^13)
  + (K : ℝ) ^ 1 * (a - g) ^ 1 * (13 * a^12 + 98136 * a^11 * g + 16276986 * a^10 * g^2 + 455334500 * a^9 * g^3 + 3809533815 * a^8 * g^4 + 12044972064 * a^7 * g^5 + 15926204028 * a^6 * g^6 + 9033729048 * a^5 * g^7 + 2116407675 * a^4 * g^8 + 182133800 * a^3 * g^9 + 4439178 * a^2 * g^10 + 16356 * a * g^11 + g^12)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (78 * a^11 + 273495 * a^10 * g + 27519170 * a^9 * g^2 + 499264005 * a^8 * g^3 + 2724711324 * a^7 * g^4 + 5468357286 * a^6 * g^5 + 4330771284 * a^5 * g^6 + 1332023370 * a^4 * g^7 + 142695030 * a^3 * g^8 + 4083891 * a^2 * g^9 + 16266 * a * g^10 + g^11)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (286 * a^10 + 467895 * a^9 * g + 28508593 * a^8 * g^2 + 331314220 * a^7 * g^3 + 1151276392 * a^6 * g^4 + 1406545378 * a^5 * g^5 + 620447590 * a^4 * g^6 + 90493852 * a^3 * g^7 + 3358690 * a^2 * g^8 + 15903 * a * g^9 + g^10)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (715 * a^9 + 546833 * a^8 * g + 19926080 * a^7 * g^2 + 144259052 * a^6 * g^3 + 304647014 * a^5 * g^4 + 209765990 * a^4 * g^5 + 44965592 * a^3 * g^6 + 2359580 * a^2 * g^7 + 14903 * a * g^8 + g^9)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (1287 * a^8 + 459458 * a^7 * g + 9778594 * a^6 * g^2 + 42164010 * a^5 * g^3 + 50209376 * a^4 * g^4 + 17087854 * a^3 * g^5 + 1367478 * a^2 * g^6 + 12902 * a * g^7 + g^8)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (1716 * a^7 + 283999 * a^6 * g + 3397284 * a^5 * g^2 + 8137131 * a^4 * g^3 + 4831612 * a^3 * g^4 + 635637 * a^2 * g^5 + 9900 * a * g^6 + g^7)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (1716 * a^6 + 129557 * a^5 * g + 819785 * a^4 * g^2 + 974366 * a^3 * g^3 + 230266 * a^2 * g^4 + 6469 * a * g^5 + g^6)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (1287 * a^5 + 42901 * a^4 * g + 130022 * a^3 * g^2 + 62562 * a^2 * g^3 + 3467 * a * g^4 + g^5)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (715 * a^4 + 9866 * a^3 * g + 11976 * a^2 * g^2 + 1466 * a * g^3 + g^4)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (286 * a^3 + 1431 * a^2 * g + 466 * a * g^2 + g^3)
  + (K : ℝ) ^ 11 * (a - g) ^ 11 * (78 * a^2 + 103 * a * g + g^2)
  + (K : ℝ) ^ 12 * (a - g) ^ 12 * (13 * a + g)
  + (K : ℝ) ^ 13 * (a - g) ^ 13

set_option maxHeartbeats 400000000 in
/-- Recursion satisfied by the fourteenth-moment correction polynomial `Q`. -/
theorem waitWeightFourteenthQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightFourteenthQ a g (K + 1) =
      g * (a^13 + 16369 * a^12 * g + 4537314 * a^11 * g^2 + 198410786 * a^10 * g^3 + 2571742175 * a^9 * g^4 + 12843262863 * a^8 * g^5 + 27971176092 * a^7 * g^6 + 27971176092 * a^6 * g^7 + 12843262863 * a^5 * g^8 + 2571742175 * a^4 * g^9 + 198410786 * a^3 * g^10 + 4537314 * a^2 * g^11 + 16369 * a * g^12 + g^13) +
        a * ((K : ℝ) + 1) * waitWeightFourteenthQ a g K -
          (a - g) ^ 14 * ((K : ℝ) + 1) ^ 14 := by
  simp only [waitWeightFourteenthQ]
  push_cast
  ring

set_option maxHeartbeats 400000000 in
/-- The exact fourteenth-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_fourteenthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 14 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 14 * g ^ t * a ^ (K - t)) =
      g * (a^13 + 16369 * a^12 * g + 4537314 * a^11 * g^2 + 198410786 * a^10 * g^3 + 2571742175 * a^9 * g^4 + 12843262863 * a^8 * g^5 + 27971176092 * a^7 * g^6 + 27971176092 * a^6 * g^7 + 12843262863 * a^5 * g^8 + 2571742175 * a^4 * g^9 + 198410786 * a^3 * g^10 + 4537314 * a^2 * g^11 + 16369 * a * g^12 + g^13) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightFourteenthQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightFourteenthQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 14 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 14 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 14 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 14 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 14 * g ^ (K + 1) := by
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
          (a - g) ^ 14 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 14 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 14 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 14 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightFourteenthQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightFourteenthQ a g (K + 1) =
          g ^ (K + 1) * (g * (a^13 + 16369 * a^12 * g + 4537314 * a^11 * g^2 + 198410786 * a^10 * g^3 + 2571742175 * a^9 * g^4 + 12843262863 * a^8 * g^5 + 27971176092 * a^7 * g^6 + 27971176092 * a^6 * g^7 + 12843262863 * a^5 * g^8 + 2571742175 * a^4 * g^9 + 198410786 * a^3 * g^10 + 4537314 * a^2 * g^11 + 16369 * a * g^12 + g^13)) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightFourteenthQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 14 * ((K : ℝ) + 1) ^ 14) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightFourteenthQ a g (K + 1)
              = g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                  waitWeightFourteenthQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * (a^13 + 16369 * a^12 * g + 4537314 * a^11 * g^2 + 198410786 * a^10 * g^3 + 2571742175 * a^9 * g^4 + 12843262863 * a^8 * g^5 + 27971176092 * a^7 * g^6 + 27971176092 * a^6 * g^7 + 12843262863 * a^5 * g^8 + 2571742175 * a^4 * g^9 + 198410786 * a^3 * g^10 + 4537314 * a^2 * g^11 + 16369 * a * g^12 + g^13) +
                a * ((K : ℝ) + 1) * waitWeightFourteenthQ a g K -
                  (a - g) ^ 14 * ((K : ℝ) + 1) ^ 14) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 16000000 in
/-- On the diagonal `a = g`, the fourteenth moment is the classical sum of
fourteenth powers times `a ^ K`. -/
theorem waitWeight_fourteenthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 14 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (3 * (K : ℝ) ^ 12 + 18 * (K : ℝ) ^ 11 + 24 * (K : ℝ) ^ 10 -
            45 * (K : ℝ) ^ 9 - 81 * (K : ℝ) ^ 8 + 144 * (K : ℝ) ^ 7 +
            182 * (K : ℝ) ^ 6 - 345 * (K : ℝ) ^ 5 - 217 * (K : ℝ) ^ 4 +
            498 * (K : ℝ) ^ 3 + 44 * (K : ℝ) ^ 2 - 315 * (K : ℝ) + 105) / 90) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 14) =
        (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (3 * (K : ℝ) ^ 12 + 18 * (K : ℝ) ^ 11 + 24 * (K : ℝ) ^ 10 -
            45 * (K : ℝ) ^ 9 - 81 * (K : ℝ) ^ 8 + 144 * (K : ℝ) ^ 7 +
            182 * (K : ℝ) ^ 6 - 345 * (K : ℝ) ^ 5 - 217 * (K : ℝ) ^ 4 +
            498 * (K : ℝ) ^ 3 + 44 * (K : ℝ) ^ 2 - 315 * (K : ℝ) + 105) / 90 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 14 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 14 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Fifth index-weighted binomial generating identities -/

/-- The falling-factorial part of order 1 in the fifth index moment. -/
private theorem binomial_fifth_first_index_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * ((k : ℕ) : ℝ) *
        x ^ k * A ^ k * B ^ (K + 5 - k)) =
      ((K : ℝ) + 5) * (A * x) *
        (B + A * x) ^ (K + 4) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 5) 0 : ℝ) * ((0 : ℕ) : ℝ) *
        x ^ 0 * A ^ 0 * B ^ (K + 5 - 0) = 0 := by simp
  rw [hzero, add_zero]
  have hterm : ∀ i ∈ Finset.range (K + 5),
      (Nat.choose (K + 5) (i + 1) : ℝ) *
          ((i + 1 : ℕ) : ℝ) *
          x ^ (i + 1) * A ^ (i + 1) *
          B ^ (K + 5 - (i + 1)) =
        ((K : ℝ) + 5) * (A * x) *
          ((Nat.choose (K + 4) i : ℝ) * (A * x) ^ i * B ^ (K + 4 - i)) := by
    intro i hi
    have hiK : i ≤ K + 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat :
        Nat.choose (K + 5) (i + 1) * (i + 1) =
          (K + 5) * Nat.choose (K + 4) i := by
      have h1 := Nat.add_one_mul_choose_eq (K + 4) (i)
      calc
        Nat.choose (K + 5) (i + 1) * (i + 1) =
            ((K + 5) * Nat.choose (K + 4) (i)) := by rw [← h1]
        _ = (K + 5) * Nat.choose (K + 4) i := by ring
    have hchoose :
        (Nat.choose (K + 5) (i + 1) : ℝ) *
            ((i + 1 : ℕ) : ℝ) =
          ((K : ℝ) + 5) * (Nat.choose (K + 4) i : ℝ) := by
      exact_mod_cast hnat
    have hsub : K + 5 - (i + 1) = K + 4 - i := by omega
    rw [hsub, hchoose]
    rw [show i + 1 = i + 1 by omega, pow_add x i 1, pow_add A i 1, mul_pow A x i]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ i ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) i : ℝ) * (A * x) ^ i * B ^ (K + 4 - i)) =
        (B + A * x) ^ (K + 4) := by
    have hadd := add_pow (A * x) B (K + 4)
    calc
      (∑ i ∈ Finset.range (K + 5),
          (Nat.choose (K + 4) i : ℝ) * (A * x) ^ i * B ^ (K + 4 - i)) =
          ∑ i ∈ Finset.range (K + 5),
            (A * x) ^ i * B ^ (K + 4 - i) * (Nat.choose (K + 4) i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = (A * x + B) ^ (K + 4) := by rw [← hadd]
      _ = (B + A * x) ^ (K + 4) := by rw [add_comm (A * x) B]
  calc
    (∑ i ∈ Finset.range (K + 5),
        ((K : ℝ) + 5) * (A * x) *
          ((Nat.choose (K + 4) i : ℝ) * (A * x) ^ i * B ^ (K + 4 - i))) =
        ((K : ℝ) + 5) * (A * x) *
          ∑ i ∈ Finset.range (K + 5),
            ((Nat.choose (K + 4) i : ℝ) * (A * x) ^ i * B ^ (K + 4 - i)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 5) * (A * x) *
        (B + A * x) ^ (K + 4) := by rw [hbin]

/-- The falling-factorial part of order 2 in the fifth index moment. -/
private theorem binomial_fifth_falling_two_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) *
        x ^ k * A ^ k * B ^ (K + 5 - k)) =
      ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 2 *
        (B + A * x) ^ (K + 3) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 5) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
        x ^ 0 * A ^ 0 * B ^ (K + 5 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 5) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) *
        x ^ (0 + 1) * A ^ (0 + 1) *
        B ^ (K + 5 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  have hterm : ∀ i ∈ Finset.range (K + 4),
      (Nat.choose (K + 5) (i + 1 + 1) : ℝ) *
          ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) *
          x ^ (i + 1 + 1) * A ^ (i + 1 + 1) *
          B ^ (K + 5 - (i + 1 + 1)) =
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 2 *
          ((Nat.choose (K + 3) i : ℝ) * (A * x) ^ i * B ^ (K + 3 - i)) := by
    intro i hi
    have hiK : i ≤ K + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat :
        Nat.choose (K + 5) (i + 1 + 1) * (i + 1 + 1) * (i + 1) =
          (K + 5) * (K + 4) * Nat.choose (K + 3) i := by
      have h1 := Nat.add_one_mul_choose_eq (K + 4) (i + 1)
      have h2 := Nat.add_one_mul_choose_eq (K + 3) (i)
      calc
        Nat.choose (K + 5) (i + 1 + 1) * (i + 1 + 1) * (i + 1) =
            ((K + 5) * Nat.choose (K + 4) (i + 1)) * (i + 1) := by rw [← h1]
        _ = (K + 5) * (Nat.choose (K + 4) (i + 1) * (i + 1)) := by ring
        _ = (K + 5) * ((K + 4) * Nat.choose (K + 3) (i)) := by rw [← h2]
        _ = (K + 5) * (K + 4) * Nat.choose (K + 3) i := by ring
    have hcast1 :
        (((i + 1 + 1 : ℕ) : ℝ) - 1) = ((i + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 5) (i + 1 + 1) : ℝ) *
            ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) =
          ((K : ℝ) + 5) * ((K : ℝ) + 4) * (Nat.choose (K + 3) i : ℝ) := by
      rw [hcast1]
      exact_mod_cast hnat
    have hsub : K + 5 - (i + 1 + 1) = K + 3 - i := by omega
    rw [hsub, hchoose]
    rw [show i + 1 + 1 = i + 2 by omega, pow_add x i 2, pow_add A i 2, mul_pow A x i]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ i ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) i : ℝ) * (A * x) ^ i * B ^ (K + 3 - i)) =
        (B + A * x) ^ (K + 3) := by
    have hadd := add_pow (A * x) B (K + 3)
    calc
      (∑ i ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) i : ℝ) * (A * x) ^ i * B ^ (K + 3 - i)) =
          ∑ i ∈ Finset.range (K + 4),
            (A * x) ^ i * B ^ (K + 3 - i) * (Nat.choose (K + 3) i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = (A * x + B) ^ (K + 3) := by rw [← hadd]
      _ = (B + A * x) ^ (K + 3) := by rw [add_comm (A * x) B]
  calc
    (∑ i ∈ Finset.range (K + 4),
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 2 *
          ((Nat.choose (K + 3) i : ℝ) * (A * x) ^ i * B ^ (K + 3 - i))) =
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 2 *
          ∑ i ∈ Finset.range (K + 4),
            ((Nat.choose (K + 3) i : ℝ) * (A * x) ^ i * B ^ (K + 3 - i)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 2 *
        (B + A * x) ^ (K + 3) := by rw [hbin]

/-- The falling-factorial part of order 3 in the fifth index moment. -/
private theorem binomial_fifth_falling_three_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) * (((k : ℕ) : ℝ) - 2) *
        x ^ k * A ^ k * B ^ (K + 5 - k)) =
      ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 3 *
        (B + A * x) ^ (K + 2) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 5) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * (((0 : ℕ) : ℝ) - 2) *
        x ^ 0 * A ^ 0 * B ^ (K + 5 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 5) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 : ℕ) : ℝ) - 2) *
        x ^ (0 + 1) * A ^ (0 + 1) *
        B ^ (K + 5 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  rw [Finset.sum_range_succ']
  have htwo :
      (Nat.choose (K + 5) (0 + 1 + 1) : ℝ) * ((0 + 1 + 1 : ℕ) : ℝ) * (((0 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 : ℕ) : ℝ) - 2) *
        x ^ (0 + 1 + 1) * A ^ (0 + 1 + 1) *
        B ^ (K + 5 - (0 + 1 + 1)) = 0 := by norm_num
  rw [htwo, add_zero]
  have hterm : ∀ i ∈ Finset.range (K + 3),
      (Nat.choose (K + 5) (i + 1 + 1 + 1) : ℝ) *
          ((i + 1 + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 + 1 : ℕ) : ℝ) - 1) * (((i + 1 + 1 + 1 : ℕ) : ℝ) - 2) *
          x ^ (i + 1 + 1 + 1) * A ^ (i + 1 + 1 + 1) *
          B ^ (K + 5 - (i + 1 + 1 + 1)) =
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 3 *
          ((Nat.choose (K + 2) i : ℝ) * (A * x) ^ i * B ^ (K + 2 - i)) := by
    intro i hi
    have hiK : i ≤ K + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat :
        Nat.choose (K + 5) (i + 1 + 1 + 1) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) =
          (K + 5) * (K + 4) * (K + 3) * Nat.choose (K + 2) i := by
      have h1 := Nat.add_one_mul_choose_eq (K + 4) (i + 1 + 1)
      have h2 := Nat.add_one_mul_choose_eq (K + 3) (i + 1)
      have h3 := Nat.add_one_mul_choose_eq (K + 2) (i)
      calc
        Nat.choose (K + 5) (i + 1 + 1 + 1) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) =
            ((K + 5) * Nat.choose (K + 4) (i + 1 + 1)) * (i + 1 + 1) * (i + 1) := by rw [← h1]
        _ = (K + 5) * (Nat.choose (K + 4) (i + 1 + 1) * (i + 1 + 1)) * (i + 1) := by ring
        _ = (K + 5) * ((K + 4) * Nat.choose (K + 3) (i + 1)) * (i + 1) := by rw [← h2]
        _ = (K + 5) * (K + 4) * (Nat.choose (K + 3) (i + 1) * (i + 1)) := by ring
        _ = (K + 5) * (K + 4) * ((K + 3) * Nat.choose (K + 2) (i)) := by rw [← h3]
        _ = (K + 5) * (K + 4) * (K + 3) * Nat.choose (K + 2) i := by ring
    have hcast1 :
        (((i + 1 + 1 + 1 : ℕ) : ℝ) - 1) = ((i + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hcast2 :
        (((i + 1 + 1 + 1 : ℕ) : ℝ) - 2) = ((i + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 5) (i + 1 + 1 + 1) : ℝ) *
            ((i + 1 + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
            (((i + 1 + 1 + 1 : ℕ) : ℝ) - 2) =
          ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (Nat.choose (K + 2) i : ℝ) := by
      rw [hcast1, hcast2]
      exact_mod_cast hnat
    have hsub : K + 5 - (i + 1 + 1 + 1) = K + 2 - i := by omega
    rw [hsub, hchoose]
    rw [show i + 1 + 1 + 1 = i + 3 by omega, pow_add x i 3, pow_add A i 3, mul_pow A x i]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ i ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) i : ℝ) * (A * x) ^ i * B ^ (K + 2 - i)) =
        (B + A * x) ^ (K + 2) := by
    have hadd := add_pow (A * x) B (K + 2)
    calc
      (∑ i ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) i : ℝ) * (A * x) ^ i * B ^ (K + 2 - i)) =
          ∑ i ∈ Finset.range (K + 3),
            (A * x) ^ i * B ^ (K + 2 - i) * (Nat.choose (K + 2) i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = (A * x + B) ^ (K + 2) := by rw [← hadd]
      _ = (B + A * x) ^ (K + 2) := by rw [add_comm (A * x) B]
  calc
    (∑ i ∈ Finset.range (K + 3),
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 3 *
          ((Nat.choose (K + 2) i : ℝ) * (A * x) ^ i * B ^ (K + 2 - i))) =
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 3 *
          ∑ i ∈ Finset.range (K + 3),
            ((Nat.choose (K + 2) i : ℝ) * (A * x) ^ i * B ^ (K + 2 - i)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 3 *
        (B + A * x) ^ (K + 2) := by rw [hbin]

/-- The falling-factorial part of order 4 in the fifth index moment. -/
private theorem binomial_fifth_falling_four_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) * (((k : ℕ) : ℝ) - 2) * (((k : ℕ) : ℝ) - 3) *
        x ^ k * A ^ k * B ^ (K + 5 - k)) =
      ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 4 *
        (B + A * x) ^ (K + 1) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 5) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * (((0 : ℕ) : ℝ) - 2) * (((0 : ℕ) : ℝ) - 3) *
        x ^ 0 * A ^ 0 * B ^ (K + 5 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 5) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 : ℕ) : ℝ) - 2) * (((0 + 1 : ℕ) : ℝ) - 3) *
        x ^ (0 + 1) * A ^ (0 + 1) *
        B ^ (K + 5 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  rw [Finset.sum_range_succ']
  have htwo :
      (Nat.choose (K + 5) (0 + 1 + 1) : ℝ) * ((0 + 1 + 1 : ℕ) : ℝ) * (((0 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 : ℕ) : ℝ) - 2) * (((0 + 1 + 1 : ℕ) : ℝ) - 3) *
        x ^ (0 + 1 + 1) * A ^ (0 + 1 + 1) *
        B ^ (K + 5 - (0 + 1 + 1)) = 0 := by norm_num
  rw [htwo, add_zero]
  rw [Finset.sum_range_succ']
  have hthree :
      (Nat.choose (K + 5) (0 + 1 + 1 + 1) : ℝ) * ((0 + 1 + 1 + 1 : ℕ) : ℝ) * (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 2) * (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 3) *
        x ^ (0 + 1 + 1 + 1) * A ^ (0 + 1 + 1 + 1) *
        B ^ (K + 5 - (0 + 1 + 1 + 1)) = 0 := by norm_num
  rw [hthree, add_zero]
  have hterm : ∀ i ∈ Finset.range (K + 2),
      (Nat.choose (K + 5) (i + 1 + 1 + 1 + 1) : ℝ) *
          ((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) * (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) * (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) *
          x ^ (i + 1 + 1 + 1 + 1) * A ^ (i + 1 + 1 + 1 + 1) *
          B ^ (K + 5 - (i + 1 + 1 + 1 + 1)) =
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 4 *
          ((Nat.choose (K + 1) i : ℝ) * (A * x) ^ i * B ^ (K + 1 - i)) := by
    intro i hi
    have hiK : i ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat :
        Nat.choose (K + 5) (i + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) =
          (K + 5) * (K + 4) * (K + 3) * (K + 2) * Nat.choose (K + 1) i := by
      have h1 := Nat.add_one_mul_choose_eq (K + 4) (i + 1 + 1 + 1)
      have h2 := Nat.add_one_mul_choose_eq (K + 3) (i + 1 + 1)
      have h3 := Nat.add_one_mul_choose_eq (K + 2) (i + 1)
      have h4 := Nat.add_one_mul_choose_eq (K + 1) (i)
      calc
        Nat.choose (K + 5) (i + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) =
            ((K + 5) * Nat.choose (K + 4) (i + 1 + 1 + 1)) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) := by rw [← h1]
        _ = (K + 5) * (Nat.choose (K + 4) (i + 1 + 1 + 1) * (i + 1 + 1 + 1)) * (i + 1 + 1) * (i + 1) := by ring
        _ = (K + 5) * ((K + 4) * Nat.choose (K + 3) (i + 1 + 1)) * (i + 1 + 1) * (i + 1) := by rw [← h2]
        _ = (K + 5) * (K + 4) * (Nat.choose (K + 3) (i + 1 + 1) * (i + 1 + 1)) * (i + 1) := by ring
        _ = (K + 5) * (K + 4) * ((K + 3) * Nat.choose (K + 2) (i + 1)) * (i + 1) := by rw [← h3]
        _ = (K + 5) * (K + 4) * (K + 3) * (Nat.choose (K + 2) (i + 1) * (i + 1)) := by ring
        _ = (K + 5) * (K + 4) * (K + 3) * ((K + 2) * Nat.choose (K + 1) (i)) := by rw [← h4]
        _ = (K + 5) * (K + 4) * (K + 3) * (K + 2) * Nat.choose (K + 1) i := by ring
    have hcast1 :
        (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) = ((i + 1 + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hcast2 :
        (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) = ((i + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hcast3 :
        (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) = ((i + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 5) (i + 1 + 1 + 1 + 1) : ℝ) *
            ((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
            (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) * (((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) =
          ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (Nat.choose (K + 1) i : ℝ) := by
      rw [hcast1, hcast2, hcast3]
      exact_mod_cast hnat
    have hsub : K + 5 - (i + 1 + 1 + 1 + 1) = K + 1 - i := by omega
    rw [hsub, hchoose]
    rw [show i + 1 + 1 + 1 + 1 = i + 4 by omega, pow_add x i 4, pow_add A i 4, mul_pow A x i]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ i ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) i : ℝ) * (A * x) ^ i * B ^ (K + 1 - i)) =
        (B + A * x) ^ (K + 1) := by
    have hadd := add_pow (A * x) B (K + 1)
    calc
      (∑ i ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) i : ℝ) * (A * x) ^ i * B ^ (K + 1 - i)) =
          ∑ i ∈ Finset.range (K + 2),
            (A * x) ^ i * B ^ (K + 1 - i) * (Nat.choose (K + 1) i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = (A * x + B) ^ (K + 1) := by rw [← hadd]
      _ = (B + A * x) ^ (K + 1) := by rw [add_comm (A * x) B]
  calc
    (∑ i ∈ Finset.range (K + 2),
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 4 *
          ((Nat.choose (K + 1) i : ℝ) * (A * x) ^ i * B ^ (K + 1 - i))) =
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 4 *
          ∑ i ∈ Finset.range (K + 2),
            ((Nat.choose (K + 1) i : ℝ) * (A * x) ^ i * B ^ (K + 1 - i)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 4 *
        (B + A * x) ^ (K + 1) := by rw [hbin]

/-- The falling-factorial part of order 5 in the fifth index moment. -/
private theorem binomial_fifth_falling_five_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) * (((k : ℕ) : ℝ) - 2) * (((k : ℕ) : ℝ) - 3) * (((k : ℕ) : ℝ) - 4) *
        x ^ k * A ^ k * B ^ (K + 5 - k)) =
      ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 5 *
        (B + A * x) ^ (K) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 5) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * (((0 : ℕ) : ℝ) - 2) * (((0 : ℕ) : ℝ) - 3) * (((0 : ℕ) : ℝ) - 4) *
        x ^ 0 * A ^ 0 * B ^ (K + 5 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 5) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 : ℕ) : ℝ) - 2) * (((0 + 1 : ℕ) : ℝ) - 3) * (((0 + 1 : ℕ) : ℝ) - 4) *
        x ^ (0 + 1) * A ^ (0 + 1) *
        B ^ (K + 5 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  rw [Finset.sum_range_succ']
  have htwo :
      (Nat.choose (K + 5) (0 + 1 + 1) : ℝ) * ((0 + 1 + 1 : ℕ) : ℝ) * (((0 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 : ℕ) : ℝ) - 2) * (((0 + 1 + 1 : ℕ) : ℝ) - 3) * (((0 + 1 + 1 : ℕ) : ℝ) - 4) *
        x ^ (0 + 1 + 1) * A ^ (0 + 1 + 1) *
        B ^ (K + 5 - (0 + 1 + 1)) = 0 := by norm_num
  rw [htwo, add_zero]
  rw [Finset.sum_range_succ']
  have hthree :
      (Nat.choose (K + 5) (0 + 1 + 1 + 1) : ℝ) * ((0 + 1 + 1 + 1 : ℕ) : ℝ) * (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 2) * (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 3) * (((0 + 1 + 1 + 1 : ℕ) : ℝ) - 4) *
        x ^ (0 + 1 + 1 + 1) * A ^ (0 + 1 + 1 + 1) *
        B ^ (K + 5 - (0 + 1 + 1 + 1)) = 0 := by norm_num
  rw [hthree, add_zero]
  rw [Finset.sum_range_succ']
  have hfour :
      (Nat.choose (K + 5) (0 + 1 + 1 + 1 + 1) : ℝ) * ((0 + 1 + 1 + 1 + 1 : ℕ) : ℝ) * (((0 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) * (((0 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) * (((0 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 4) *
        x ^ (0 + 1 + 1 + 1 + 1) * A ^ (0 + 1 + 1 + 1 + 1) *
        B ^ (K + 5 - (0 + 1 + 1 + 1 + 1)) = 0 := by norm_num
  rw [hfour, add_zero]
  have hterm : ∀ i ∈ Finset.range (K + 1),
      (Nat.choose (K + 5) (i + 1 + 1 + 1 + 1 + 1) : ℝ) *
          ((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) * (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) * (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) * (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 4) *
          x ^ (i + 1 + 1 + 1 + 1 + 1) * A ^ (i + 1 + 1 + 1 + 1 + 1) *
          B ^ (K + 5 - (i + 1 + 1 + 1 + 1 + 1)) =
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 5 *
          ((Nat.choose (K) i : ℝ) * (A * x) ^ i * B ^ (K - i)) := by
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat :
        Nat.choose (K + 5) (i + 1 + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) =
          (K + 5) * (K + 4) * (K + 3) * (K + 2) * (K + 1) * Nat.choose (K) i := by
      have h1 := Nat.add_one_mul_choose_eq (K + 4) (i + 1 + 1 + 1 + 1)
      have h2 := Nat.add_one_mul_choose_eq (K + 3) (i + 1 + 1 + 1)
      have h3 := Nat.add_one_mul_choose_eq (K + 2) (i + 1 + 1)
      have h4 := Nat.add_one_mul_choose_eq (K + 1) (i + 1)
      have h5 := Nat.add_one_mul_choose_eq (K) (i)
      calc
        Nat.choose (K + 5) (i + 1 + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) =
            ((K + 5) * Nat.choose (K + 4) (i + 1 + 1 + 1 + 1)) * (i + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) := by rw [← h1]
        _ = (K + 5) * (Nat.choose (K + 4) (i + 1 + 1 + 1 + 1) * (i + 1 + 1 + 1 + 1)) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) := by ring
        _ = (K + 5) * ((K + 4) * Nat.choose (K + 3) (i + 1 + 1 + 1)) * (i + 1 + 1 + 1) * (i + 1 + 1) * (i + 1) := by rw [← h2]
        _ = (K + 5) * (K + 4) * (Nat.choose (K + 3) (i + 1 + 1 + 1) * (i + 1 + 1 + 1)) * (i + 1 + 1) * (i + 1) := by ring
        _ = (K + 5) * (K + 4) * ((K + 3) * Nat.choose (K + 2) (i + 1 + 1)) * (i + 1 + 1) * (i + 1) := by rw [← h3]
        _ = (K + 5) * (K + 4) * (K + 3) * (Nat.choose (K + 2) (i + 1 + 1) * (i + 1 + 1)) * (i + 1) := by ring
        _ = (K + 5) * (K + 4) * (K + 3) * ((K + 2) * Nat.choose (K + 1) (i + 1)) * (i + 1) := by rw [← h4]
        _ = (K + 5) * (K + 4) * (K + 3) * (K + 2) * (Nat.choose (K + 1) (i + 1) * (i + 1)) := by ring
        _ = (K + 5) * (K + 4) * (K + 3) * (K + 2) * ((K + 1) * Nat.choose (K) (i)) := by rw [← h5]
        _ = (K + 5) * (K + 4) * (K + 3) * (K + 2) * (K + 1) * Nat.choose (K) i := by ring
    have hcast1 :
        (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) = ((i + 1 + 1 + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hcast2 :
        (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) = ((i + 1 + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hcast3 :
        (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) = ((i + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hcast4 :
        (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 4) = ((i + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 5) (i + 1 + 1 + 1 + 1 + 1) : ℝ) *
            ((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
            (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 2) * (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 3) * (((i + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) - 4) =
          ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (Nat.choose (K) i : ℝ) := by
      rw [hcast1, hcast2, hcast3, hcast4]
      exact_mod_cast hnat
    have hsub : K + 5 - (i + 1 + 1 + 1 + 1 + 1) = K - i := by omega
    rw [hsub, hchoose]
    rw [show i + 1 + 1 + 1 + 1 + 1 = i + 5 by omega, pow_add x i 5, pow_add A i 5, mul_pow A x i]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ i ∈ Finset.range (K + 1),
          (Nat.choose (K) i : ℝ) * (A * x) ^ i * B ^ (K - i)) =
        (B + A * x) ^ (K) := by
    have hadd := add_pow (A * x) B (K)
    calc
      (∑ i ∈ Finset.range (K + 1),
          (Nat.choose (K) i : ℝ) * (A * x) ^ i * B ^ (K - i)) =
          ∑ i ∈ Finset.range (K + 1),
            (A * x) ^ i * B ^ (K - i) * (Nat.choose (K) i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = (A * x + B) ^ (K) := by rw [← hadd]
      _ = (B + A * x) ^ (K) := by rw [add_comm (A * x) B]
  calc
    (∑ i ∈ Finset.range (K + 1),
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 5 *
          ((Nat.choose (K) i : ℝ) * (A * x) ^ i * B ^ (K - i))) =
        ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 5 *
          ∑ i ∈ Finset.range (K + 1),
            ((Nat.choose (K) i : ℝ) * (A * x) ^ i * B ^ (K - i)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 5 *
        (B + A * x) ^ (K) := by rw [hbin]

/-- The fifth index-weighted geometric binomial sum. -/
private theorem binomial_fifth_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
        A ^ k * B ^ (K + 5 - k)) =
      ((K : ℝ) + 5) *
        (((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            (A * x) ^ 5 * (B + A * x) ^ K +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) *
            (A * x) ^ 4 * (B + A * x) ^ (K + 1) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 3 *
            (B + A * x) ^ (K + 2) +
          15 * ((K : ℝ) + 4) * (A * x) ^ 2 * (B + A * x) ^ (K + 3) +
          (A * x) * (B + A * x) ^ (K + 4)) := by
  calc
    (∑ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
        A ^ k * B ^ (K + 5 - k)) =
        (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
            ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) *
            x ^ k * A ^ k * B ^ (K + 5 - k)) +
        10 * (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
            ((k : ℝ) - 2) * ((k : ℝ) - 3) *
            x ^ k * A ^ k * B ^ (K + 5 - k)) +
        25 * (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
            ((k : ℝ) - 2) *
            x ^ k * A ^ k * B ^ (K + 5 - k)) +
        15 * (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
            x ^ k * A ^ k * B ^ (K + 5 - k)) +
        (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) * x ^ k *
            A ^ k * B ^ (K + 5 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 5 *
          (B + A * x) ^ K +
        10 * (((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
          ((K : ℝ) + 2) * (A * x) ^ 4 * (B + A * x) ^ (K + 1)) +
        25 * (((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
          (A * x) ^ 3 * (B + A * x) ^ (K + 2)) +
        15 * (((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 2 *
          (B + A * x) ^ (K + 3)) +
        ((K : ℝ) + 5) * (A * x) * (B + A * x) ^ (K + 4) := by
      rw [binomial_fifth_falling_five_pow_sum,
        binomial_fifth_falling_four_pow_sum,
        binomial_fifth_falling_three_pow_sum,
        binomial_fifth_falling_two_pow_sum,
        binomial_fifth_first_index_pow_sum]
    _ = ((K : ℝ) + 5) *
        (((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            (A * x) ^ 5 * (B + A * x) ^ K +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) *
            (A * x) ^ 4 * (B + A * x) ^ (K + 1) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 3 *
            (B + A * x) ^ (K + 2) +
          15 * ((K : ℝ) + 4) * (A * x) ^ 2 * (B + A * x) ^ (K + 3) +
          (A * x) * (B + A * x) ^ (K + 4)) := by ring

/-- Fifth index-weighted binomial sum with an extra shifted power on both rates. -/
private theorem binomial_fifth_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
        A ^ (k + 1) * B ^ (K + 5 - k + 1)) =
      ((K : ℝ) + 5) *
        (A ^ 2 * B * x * (B + A * x) ^ (K + 4) +
          15 * ((K : ℝ) + 4) * A ^ 3 * B * x ^ 2 * (B + A * x) ^ (K + 3) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * A ^ 4 * B * x ^ 3 *
            (B + A * x) ^ (K + 2) +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * A ^ 5 * B * x ^ 4 *
            (B + A * x) ^ (K + 1) +
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            A ^ 6 * B * x ^ 5 * (B + A * x) ^ K) := by
  have hfac : ∀ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
          A ^ (k + 1) * B ^ (K + 5 - k + 1) =
        A * B * ((Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
          A ^ k * B ^ (K + 5 - k)) := by
    intro k hk
    have hk' : k ≤ K + 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 5 - k + 1 = (K + 5 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 5 - k)]
    ring
  calc
    (∑ k ∈ Finset.range (K + 6),
        (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
          A ^ (k + 1) * B ^ (K + 5 - k + 1)) =
        ∑ k ∈ Finset.range (K + 6),
          A * B * ((Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            A ^ k * B ^ (K + 5 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 6),
          ((Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            A ^ k * B ^ (K + 5 - k)) := by
      rw [Finset.mul_sum]
    _ = A * B * (((K : ℝ) + 5) *
        (((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            (A * x) ^ 5 * (B + A * x) ^ K +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) *
            (A * x) ^ 4 * (B + A * x) ^ (K + 1) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 3 *
            (B + A * x) ^ (K + 2) +
          15 * ((K : ℝ) + 4) * (A * x) ^ 2 * (B + A * x) ^ (K + 3) +
          (A * x) * (B + A * x) ^ (K + 4))) := by
      rw [binomial_fifth_pow_sum]
    _ = ((K : ℝ) + 5) *
        (A ^ 2 * B * x * (B + A * x) ^ (K + 4) +
          15 * ((K : ℝ) + 4) * A ^ 3 * B * x ^ 2 * (B + A * x) ^ (K + 3) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * A ^ 4 * B * x ^ 3 *
            (B + A * x) ^ (K + 2) +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * A ^ 5 * B * x ^ 4 *
            (B + A * x) ^ (K + 1) +
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            A ^ 6 * B * x ^ 5 * (B + A * x) ^ K) := by ring

/-- All-order fifth index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_quintic_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            waitWeight a g k) =
      ((K : ℝ) + 5) *
        (a ^ 2 * x * (1 + a * x) ^ (K + 4) +
          15 * ((K : ℝ) + 4) * a ^ 3 * x ^ 2 * (1 + a * x) ^ (K + 3) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * a ^ 4 * x ^ 3 *
            (1 + a * x) ^ (K + 2) +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 5 * x ^ 4 *
            (1 + a * x) ^ (K + 1) +
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            a ^ 6 * x ^ 5 * (1 + a * x) ^ K -
          g ^ 2 * x * (1 + g * x) ^ (K + 4) -
          15 * ((K : ℝ) + 4) * g ^ 3 * x ^ 2 * (1 + g * x) ^ (K + 3) -
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * g ^ 4 * x ^ 3 *
            (1 + g * x) ^ (K + 2) -
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 5 * x ^ 4 *
            (1 + g * x) ^ (K + 1) -
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            g ^ 6 * x ^ 5 * (1 + g * x) ^ K) := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 6),
            (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_fifth_mul_pow_sum a 1 x K
  have hg := binomial_fifth_mul_pow_sum g 1 x K
  have ha' :
      (∑ k ∈ Finset.range (K + 6),
        (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
          a ^ (k + 1) * 1 ^ (K + 5 - k + 1)) =
        ∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            a ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hg' :
      (∑ k ∈ Finset.range (K + 6),
        (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
          g ^ (k + 1) * 1 ^ (K + 5 - k + 1)) =
        ∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            g ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [← ha', ha, ← hg', hg]
  ring

/-- Value of the fifth index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_quintic_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 *
            waitWeight a g k) =
      ((K : ℝ) + 5) *
        (a ^ 2 * (1 + a) ^ (K + 4) +
          15 * ((K : ℝ) + 4) * a ^ 3 * (1 + a) ^ (K + 3) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * a ^ 4 * (1 + a) ^ (K + 2) +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 5 * (1 + a) ^ (K + 1) +
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            a ^ 6 * (1 + a) ^ K -
          g ^ 2 * (1 + g) ^ (K + 4) -
          15 * ((K : ℝ) + 4) * g ^ 3 * (1 + g) ^ (K + 3) -
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * g ^ 4 * (1 + g) ^ (K + 2) -
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 5 * (1 + g) ^ (K + 1) -
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            g ^ 6 * (1 + g) ^ K) := by
  have h := waitWeight_binomial_quintic_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order fifth index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_quintic_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 5 - k)) =
      ((K : ℝ) + 5) *
        ((a ^ 2 * b * x * (b + a * x) ^ (K + 4) +
          15 * ((K : ℝ) + 4) * a ^ 3 * b * x ^ 2 * (b + a * x) ^ (K + 3) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * a ^ 4 * b * x ^ 3 *
            (b + a * x) ^ (K + 2) +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 5 * b * x ^ 4 *
            (b + a * x) ^ (K + 1) +
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            a ^ 6 * b * x ^ 5 * (b + a * x) ^ K) -
          (a ^ 2 * h * x * (h + a * x) ^ (K + 4) +
                    15 * ((K : ℝ) + 4) * a ^ 3 * h * x ^ 2 * (h + a * x) ^ (K + 3) +
                    25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * a ^ 4 * h * x ^ 3 *
                      (h + a * x) ^ (K + 2) +
                    10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 5 * h * x ^ 4 *
                      (h + a * x) ^ (K + 1) +
                    ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
                      a ^ 6 * h * x ^ 5 * (h + a * x) ^ K) -
          (g ^ 2 * b * x * (b + g * x) ^ (K + 4) +
                    15 * ((K : ℝ) + 4) * g ^ 3 * b * x ^ 2 * (b + g * x) ^ (K + 3) +
                    25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * g ^ 4 * b * x ^ 3 *
                      (b + g * x) ^ (K + 2) +
                    10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 5 * b * x ^ 4 *
                      (b + g * x) ^ (K + 1) +
                    ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
                      g ^ 6 * b * x ^ 5 * (b + g * x) ^ K) +
          (g ^ 2 * h * x * (h + g * x) ^ (K + 4) +
                    15 * ((K : ℝ) + 4) * g ^ 3 * h * x ^ 2 * (h + g * x) ^ (K + 3) +
                    25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * g ^ 4 * h * x ^ 3 *
                      (h + g * x) ^ (K + 2) +
                    10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 5 * h * x ^ 4 *
                      (h + g * x) ^ (K + 1) +
                    ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
                      g ^ 6 * h * x ^ 5 * (h + g * x) ^ K)) := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 6),
            (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 5 - k)) =
        ∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 5 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 6),
      (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 5 - k)) =
        (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            a ^ (k + 1) * b ^ (K + 5 - k + 1) -
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            a ^ (k + 1) * h ^ (K + 5 - k + 1) -
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            g ^ (k + 1) * b ^ (K + 5 - k + 1) +
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 * x ^ k *
            g ^ (k + 1) * h ^ (K + 5 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 5 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_fifth_mul_pow_sum a b x K,
    binomial_fifth_mul_pow_sum a h x K,
    binomial_fifth_mul_pow_sum g b x K,
    binomial_fifth_mul_pow_sum g h x K]
  ring

/-- Value of the fifth index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_quintic_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 6),
          (Nat.choose (K + 5) k : ℝ) * (k : ℝ) ^ 5 *
            waitWeight a g k * waitWeight b h (K + 5 - k)) =
      ((K : ℝ) + 5) *
        ((a ^ 2 * b * (b + a) ^ (K + 4) +
          15 * ((K : ℝ) + 4) * a ^ 3 * b * (b + a) ^ (K + 3) +
          25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * a ^ 4 * b * (b + a) ^ (K + 2) +
          10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 5 * b * (b + a) ^ (K + 1) +
          ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            a ^ 6 * b * (b + a) ^ K) -
          (a ^ 2 * h * (h + a) ^ (K + 4) +
                    15 * ((K : ℝ) + 4) * a ^ 3 * h * (h + a) ^ (K + 3) +
                    25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * a ^ 4 * h * (h + a) ^ (K + 2) +
                    10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * a ^ 5 * h * (h + a) ^ (K + 1) +
                    ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
                      a ^ 6 * h * (h + a) ^ K) -
          (g ^ 2 * b * (b + g) ^ (K + 4) +
                    15 * ((K : ℝ) + 4) * g ^ 3 * b * (b + g) ^ (K + 3) +
                    25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * g ^ 4 * b * (b + g) ^ (K + 2) +
                    10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 5 * b * (b + g) ^ (K + 1) +
                    ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
                      g ^ 6 * b * (b + g) ^ K) +
          (g ^ 2 * h * (h + g) ^ (K + 4) +
                    15 * ((K : ℝ) + 4) * g ^ 3 * h * (h + g) ^ (K + 3) +
                    25 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * g ^ 4 * h * (h + g) ^ (K + 2) +
                    10 * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * g ^ 5 * h * (h + g) ^ (K + 1) +
                    ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
                      g ^ 6 * h * (h + g) ^ K)) := by
  have h := waitWeight_binomial_cross_quintic_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightFourteenthMomentAndFifthBinomialIndexMoments
