import Trial.Power.Axioms.WaitWeightEleventhMoment

/-!
# Twelfth wait-weight moment and third index-weighted binomial moments

This file extends the merged wait-weight moment development beyond the
eleventh moment and the second index-weighted binomial transforms.

* `waitWeightTwelfthQ`: the explicit polynomial multiplying
  `g ^ (K + 1) * (K + 1)` in the twelfth-moment identity;
* `waitWeight_twelfthMoment` and `waitWeight_twelfthMoment_diag`: the exact
  twelfth-moment identity for arbitrary real rates and its diagonal
  Faulhaber closed form;
* all-order division-free binomial transforms weighted by the cube of the
  index, for a single wait-weight sequence and for cross-convolutions of two
  independent rate pairs, with their `x = 1` specialisations.

All identities are division-free and hold for arbitrary real rates and every
horizon `K`.
-/

namespace SafeAgents.TwoRates.WaitWeightTwelfthMomentAndThirdBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits

/-! ## Twelfth moment -/

/-- The polynomial `Q` in the twelfth-moment identity. -/
noncomputable def waitWeightTwelfthQ (a g : ℝ) (K : ℕ) : ℝ :=
  (a^11 + 4083 * a^10 * g + 478271 * a^9 * g^2 + 10187685 * a^8 * g^3 + 66318474 * a^7 * g^4 + 162512286 * a^6 * g^5 + 162512286 * a^5 * g^6 + 66318474 * a^4 * g^7 + 10187685 * a^3 * g^8 + 478271 * a^2 * g^9 + 4083 * a * g^10 + g^11)
  + (K : ℝ) * (a - g) * (11 * a^10 + 20360 * a^9 * g + 1373733 * a^8 * g^2 + 17627904 * a^7 * g^3 + 68166798 * a^6 * g^4 + 94345488 * a^5 * g^5 + 48690570 * a^4 * g^6 + 8813952 * a^3 * g^7 + 457911 * a^2 * g^8 + 4072 * a * g^9 + g^10)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (55 * a^9 + 46553 * a^8 * g + 1830260 * a^7 * g^2 + 14245028 * a^6 * g^3 + 32561594 * a^5 * g^4 + 24699470 * a^4 * g^5 + 6051572 * a^3 * g^6 + 395060 * a^2 * g^7 + 4007 * a * g^8 + g^9)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (165 * a^8 + 64052 * a^7 * g + 1447552 * a^6 * g^2 + 6614004 * a^5 * g^3 + 8414210 * a^4 * g^4 + 3126220 * a^3 * g^5 + 288408 * a^2 * g^6 + 3788 * a * g^7 + g^8)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (330 * a^7 + 58543 * a^6 * g + 736026 * a^5 * g^2 + 1853427 * a^4 * g^3 + 1170622 * a^3 * g^4 + 169437 * a^2 * g^5 + 3294 * a * g^6 + g^7)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (462 * a^6 + 36959 * a^5 * g + 244205 * a^4 * g^2 + 304250 * a^3 * g^3 + 76900 * a^2 * g^4 + 2503 * a * g^5 + g^6)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (462 * a^5 + 16171 * a^4 * g + 51014 * a^3 * g^2 + 25812 * a^2 * g^3 + 1580 * a * g^4 + g^5)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (330 * a^4 + 4751 * a^3 * g + 6009 * a^2 * g^2 + 789 * a * g^3 + g^4)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (165 * a^3 + 859 * a^2 * g + 295 * a * g^2 + g^3)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (55 * a^2 + 76 * a * g + g^2)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (11 * a + g)
  + (K : ℝ) ^ 11 * (a - g) ^ 11

set_option maxHeartbeats 8000000 in
/-- Recursion satisfied by the twelfth-moment correction polynomial `Q`. -/
theorem waitWeightTwelfthQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightTwelfthQ a g (K + 1) =
      g * (a^11 + 4083 * a^10 * g + 478271 * a^9 * g^2 + 10187685 * a^8 * g^3 + 66318474 * a^7 * g^4 + 162512286 * a^6 * g^5 + 162512286 * a^5 * g^6 + 66318474 * a^4 * g^7 + 10187685 * a^3 * g^8 + 478271 * a^2 * g^9 + 4083 * a * g^10 + g^11) +
        a * ((K : ℝ) + 1) * waitWeightTwelfthQ a g K -
          (a - g) ^ 12 * ((K : ℝ) + 1) ^ 12 := by
  simp only [waitWeightTwelfthQ]
  push_cast
  ring

set_option maxHeartbeats 16000000 in
/-- The exact twelfth-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_twelfthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 12 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 12 * g ^ t * a ^ (K - t)) =
      g * (a^11 + 4083 * a^10 * g + 478271 * a^9 * g^2 + 10187685 * a^8 * g^3 + 66318474 * a^7 * g^4 + 162512286 * a^6 * g^5 + 162512286 * a^5 * g^6 + 66318474 * a^4 * g^7 + 10187685 * a^3 * g^8 + 478271 * a^2 * g^9 + 4083 * a * g^10 + g^11) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightTwelfthQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightTwelfthQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 12 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 12 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 12 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 12 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 12 * g ^ (K + 1) := by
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
          (a - g) ^ 12 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 12 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 12 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 12 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightTwelfthQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightTwelfthQ a g (K + 1) =
          g ^ (K + 1) * (g * (a^11 + 4083 * a^10 * g + 478271 * a^9 * g^2 + 10187685 * a^8 * g^3 + 66318474 * a^7 * g^4 + 162512286 * a^6 * g^5 + 162512286 * a^5 * g^6 + 66318474 * a^4 * g^7 + 10187685 * a^3 * g^8 + 478271 * a^2 * g^9 + 4083 * a * g^10 + g^11)) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightTwelfthQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 12 * ((K : ℝ) + 1) ^ 12) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightTwelfthQ a g (K + 1)
              = g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                  waitWeightTwelfthQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * (a^11 + 4083 * a^10 * g + 478271 * a^9 * g^2 + 10187685 * a^8 * g^3 + 66318474 * a^7 * g^4 + 162512286 * a^6 * g^5 + 162512286 * a^5 * g^6 + 66318474 * a^4 * g^7 + 10187685 * a^3 * g^8 + 478271 * a^2 * g^9 + 4083 * a * g^10 + g^11) +
                a * ((K : ℝ) + 1) * waitWeightTwelfthQ a g K -
                  (a - g) ^ 12 * ((K : ℝ) + 1) ^ 12) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 4000000 in
/-- On the diagonal `a = g`, the twelfth moment is the classical sum of
twelfth powers times `a ^ K`. -/
theorem waitWeight_twelfthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 12 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (105 * (K : ℝ) ^ 10 + 525 * (K : ℝ) ^ 9 + 525 * (K : ℝ) ^ 8 -
            1050 * (K : ℝ) ^ 7 - 1190 * (K : ℝ) ^ 6 + 2310 * (K : ℝ) ^ 5 +
            1420 * (K : ℝ) ^ 4 - 3285 * (K : ℝ) ^ 3 - 287 * (K : ℝ) ^ 2 +
            2073 * (K : ℝ) - 691) / 2730) * a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 12) =
        (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (105 * (K : ℝ) ^ 10 + 525 * (K : ℝ) ^ 9 + 525 * (K : ℝ) ^ 8 -
            1050 * (K : ℝ) ^ 7 - 1190 * (K : ℝ) ^ 6 + 2310 * (K : ℝ) ^ 5 +
            1420 * (K : ℝ) ^ 4 - 3285 * (K : ℝ) ^ 3 - 287 * (K : ℝ) ^ 2 +
            2073 * (K : ℝ) - 691) / 2730 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 12 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 12 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]


/-! ## Third index-weighted binomial generating identities -/

/-- The falling-factorial part `k (k - 1) (k - 2)` of the third index moment. -/
private theorem binomial_third_falling_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) *
        x ^ k * A ^ k * B ^ (K + 3 - k)) =
      ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
        (A * x) ^ 3 * (B + A * x) ^ K := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 3) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
        (((0 : ℕ) : ℝ) - 2) * x ^ 0 * A ^ 0 * B ^ (K + 3 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 3) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) *
        (((0 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 : ℕ) : ℝ) - 2) *
        x ^ (0 + 1) * A ^ (0 + 1) * B ^ (K + 3 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  rw [Finset.sum_range_succ']
  have htwo :
      (Nat.choose (K + 3) (0 + 1 + 1) : ℝ) * ((0 + 1 + 1 : ℕ) : ℝ) *
        (((0 + 1 + 1 : ℕ) : ℝ) - 1) * (((0 + 1 + 1 : ℕ) : ℝ) - 2) *
        x ^ (0 + 1 + 1) * A ^ (0 + 1 + 1) *
        B ^ (K + 3 - (0 + 1 + 1)) = 0 := by norm_num
  rw [htwo, add_zero]
  have hterm : ∀ j ∈ Finset.range (K + 1),
      (Nat.choose (K + 3) (j + 1 + 1 + 1) : ℝ) *
          ((j + 1 + 1 + 1 : ℕ) : ℝ) *
          (((j + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
          (((j + 1 + 1 + 1 : ℕ) : ℝ) - 2) *
          x ^ (j + 1 + 1 + 1) * A ^ (j + 1 + 1 + 1) *
          B ^ (K + 3 - (j + 1 + 1 + 1)) =
        ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 3 *
          ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat :
        Nat.choose (K + 3) (j + 1 + 1 + 1) * (j + 1 + 1 + 1) *
            (j + 1 + 1) * (j + 1) =
          (K + 3) * (K + 2) * (K + 1) * Nat.choose K j := by
      have h₁ := Nat.add_one_mul_choose_eq (K + 2) (j + 1 + 1)
      have h₂ := Nat.add_one_mul_choose_eq (K + 1) (j + 1)
      have h₃ := Nat.add_one_mul_choose_eq K j
      calc
        Nat.choose (K + 3) (j + 1 + 1 + 1) * (j + 1 + 1 + 1) *
            (j + 1 + 1) * (j + 1) =
            ((K + 3) * Nat.choose (K + 2) (j + 1 + 1)) *
              (j + 1 + 1) * (j + 1) := by rw [← h₁]
        _ = (K + 3) * (Nat.choose (K + 2) (j + 1 + 1) *
              (j + 1 + 1)) * (j + 1) := by ring
        _ = (K + 3) * ((K + 2) * Nat.choose (K + 1) (j + 1)) * (j + 1) := by
              rw [← h₂]
        _ = (K + 3) * (K + 2) * (Nat.choose (K + 1) (j + 1) * (j + 1)) := by ring
        _ = (K + 3) * (K + 2) * ((K + 1) * Nat.choose K j) := by rw [← h₃]
        _ = (K + 3) * (K + 2) * (K + 1) * Nat.choose K j := by ring
    have hcast1 :
        (((j + 1 + 1 + 1 : ℕ) : ℝ) - 1) = ((j + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hcast2 :
        (((j + 1 + 1 + 1 : ℕ) : ℝ) - 2) = ((j + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 3) (j + 1 + 1 + 1) : ℝ) *
            ((j + 1 + 1 + 1 : ℕ) : ℝ) *
            (((j + 1 + 1 + 1 : ℕ) : ℝ) - 1) *
            (((j + 1 + 1 + 1 : ℕ) : ℝ) - 2) =
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            (Nat.choose K j : ℝ) := by
      rw [hcast1, hcast2]
      exact_mod_cast hnat
    have hsub : K + 3 - (j + 1 + 1 + 1) = K - j := by omega
    rw [hsub, hchoose]
    rw [show j + 1 + 1 + 1 = j + 3 by omega, pow_add x j 3,
      pow_add A j 3, mul_pow A x j]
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
        ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 3 *
          ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j))) =
        ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 3 *
          ∑ j ∈ Finset.range (K + 1),
            ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
        (A * x) ^ 3 * (B + A * x) ^ K := by rw [hbin]

/-- The falling-factorial part `k (k - 1)` of the third index moment. -/
private theorem binomial_third_falling_two_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
        x ^ k * A ^ k * B ^ (K + 3 - k)) =
      ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 2 * (B + A * x) ^ (K + 1) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 3) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
        x ^ 0 * A ^ 0 * B ^ (K + 3 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 3) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) *
        (((0 + 1 : ℕ) : ℝ) - 1) * x ^ (0 + 1) * A ^ (0 + 1) *
        B ^ (K + 3 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  have hterm : ∀ j ∈ Finset.range (K + 2),
      (Nat.choose (K + 3) (j + 1 + 1) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) *
          (((j + 1 + 1 : ℕ) : ℝ) - 1) * x ^ (j + 1 + 1) *
          A ^ (j + 1 + 1) * B ^ (K + 3 - (j + 1 + 1)) =
        ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 2 *
          ((Nat.choose (K + 1) j : ℝ) * (A * x) ^ j * B ^ (K + 1 - j)) := by
    intro j hj
    have hjK : j ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat :
        Nat.choose (K + 3) (j + 1 + 1) * (j + 1 + 1) * (j + 1) =
          (K + 3) * (K + 2) * Nat.choose (K + 1) j := by
      have h₁ := Nat.add_one_mul_choose_eq (K + 2) (j + 1)
      have h₂ := Nat.add_one_mul_choose_eq (K + 1) j
      calc
        Nat.choose (K + 3) (j + 1 + 1) * (j + 1 + 1) * (j + 1) =
            ((K + 3) * Nat.choose (K + 2) (j + 1)) * (j + 1) := by rw [← h₁]
        _ = (K + 3) * (Nat.choose (K + 2) (j + 1) * (j + 1)) := by ring
        _ = (K + 3) * ((K + 2) * Nat.choose (K + 1) j) := by rw [← h₂]
        _ = (K + 3) * (K + 2) * Nat.choose (K + 1) j := by ring
    have hcast :
        (((j + 1 + 1 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 3) (j + 1 + 1) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) *
            (((j + 1 + 1 : ℕ) : ℝ) - 1) =
          ((K : ℝ) + 3) * ((K : ℝ) + 2) * (Nat.choose (K + 1) j : ℝ) := by
      rw [hcast]
      exact_mod_cast hnat
    have hsub : K + 3 - (j + 1 + 1) = K + 1 - j := by omega
    rw [hsub, hchoose]
    rw [show j + 1 + 1 = j + 2 by omega, pow_add x j 2,
      pow_add A j 2, mul_pow A x j]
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
        ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 2 *
          ((Nat.choose (K + 1) j : ℝ) * (A * x) ^ j * B ^ (K + 1 - j))) =
        ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 2 *
          ∑ j ∈ Finset.range (K + 2),
            ((Nat.choose (K + 1) j : ℝ) * (A * x) ^ j * B ^ (K + 1 - j)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 2 *
        (B + A * x) ^ (K + 1) := by rw [hbin]

/-- The first index-weighted geometric binomial sum in the third index moment. -/
private theorem binomial_third_first_index_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) * x ^ k *
        A ^ k * B ^ (K + 3 - k)) =
      ((K : ℝ) + 3) * (A * x) * (B + A * x) ^ (K + 2) := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 3) 0 : ℝ) * ((0 : ℕ) : ℝ) * x ^ 0 *
        A ^ 0 * B ^ (K + 3 - 0) = 0 := by simp
  rw [hzero, add_zero]
  have hterm : ∀ j ∈ Finset.range (K + 3),
      (Nat.choose (K + 3) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) *
          x ^ (j + 1) * A ^ (j + 1) * B ^ (K + 3 - (j + 1)) =
        ((K : ℝ) + 3) * (A * x) *
          ((Nat.choose (K + 2) j : ℝ) * (A * x) ^ j * B ^ (K + 2 - j)) := by
    intro j hj
    have hjK : j ≤ K + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose :
        (Nat.choose (K + 3) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((K : ℝ) + 3) * (Nat.choose (K + 2) j : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (K + 2) j
      exact_mod_cast h.symm
    have hsub : K + 3 - (j + 1) = K + 2 - j := by omega
    rw [hsub, hchoose, pow_succ x j, pow_succ A j, mul_pow A x j]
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
        ((K : ℝ) + 3) * (A * x) *
          ((Nat.choose (K + 2) j : ℝ) * (A * x) ^ j * B ^ (K + 2 - j))) =
        ((K : ℝ) + 3) * (A * x) *
          ∑ j ∈ Finset.range (K + 3),
            ((Nat.choose (K + 2) j : ℝ) * (A * x) ^ j * B ^ (K + 2 - j)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 3) * (A * x) * (B + A * x) ^ (K + 2) := by rw [hbin]

/-- The third index-weighted geometric binomial sum. -/
private theorem binomial_cube_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
        A ^ k * B ^ (K + 3 - k)) =
      ((K : ℝ) + 3) *
        (((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 3 * (B + A * x) ^ K +
          3 * ((K : ℝ) + 2) * (A * x) ^ 2 * (B + A * x) ^ (K + 1) +
            (A * x) * (B + A * x) ^ (K + 2)) := by
  calc
    (∑ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
        A ^ k * B ^ (K + 3 - k)) =
        (∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) *
            x ^ k * A ^ k * B ^ (K + 3 - k)) +
        3 * (∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) *
            x ^ k * A ^ k * B ^ (K + 3 - k)) +
        (∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) * x ^ k *
            A ^ k * B ^ (K + 3 - k)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
          (A * x) ^ 3 * (B + A * x) ^ K +
        3 * (((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 2 *
          (B + A * x) ^ (K + 1)) +
        ((K : ℝ) + 3) * (A * x) * (B + A * x) ^ (K + 2) := by
      rw [binomial_third_falling_pow_sum, binomial_third_falling_two_pow_sum,
        binomial_third_first_index_pow_sum]
    _ = ((K : ℝ) + 3) *
        (((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 3 * (B + A * x) ^ K +
          3 * ((K : ℝ) + 2) * (A * x) ^ 2 * (B + A * x) ^ (K + 1) +
            (A * x) * (B + A * x) ^ (K + 2)) := by ring

/-- Third index-weighted binomial sum with an extra shifted power on both
rates. -/
private theorem binomial_cube_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
        A ^ (k + 1) * B ^ (K + 3 - k + 1)) =
      ((K : ℝ) + 3) *
        (A ^ 2 * B * x * (B + A * x) ^ (K + 2) +
          3 * ((K : ℝ) + 2) * A ^ 3 * B * x ^ 2 * (B + A * x) ^ (K + 1) +
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * A ^ 4 * B * x ^ 3 *
            (B + A * x) ^ K) := by
  have hfac : ∀ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
          A ^ (k + 1) * B ^ (K + 3 - k + 1) =
        A * B * ((Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
          A ^ k * B ^ (K + 3 - k)) := by
    intro k hk
    have hk' : k ≤ K + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 3 - k + 1 = (K + 3 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 3 - k)]
    ring
  calc
    (∑ k ∈ Finset.range (K + 4),
        (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
          A ^ (k + 1) * B ^ (K + 3 - k + 1)) =
        ∑ k ∈ Finset.range (K + 4),
          A * B * ((Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            A ^ k * B ^ (K + 3 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 4),
          ((Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            A ^ k * B ^ (K + 3 - k)) := by
      rw [Finset.mul_sum]
    _ = A * B * (((K : ℝ) + 3) *
        (((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 3 * (B + A * x) ^ K +
          3 * ((K : ℝ) + 2) * (A * x) ^ 2 * (B + A * x) ^ (K + 1) +
            (A * x) * (B + A * x) ^ (K + 2))) := by
      rw [binomial_cube_pow_sum]
    _ = ((K : ℝ) + 3) *
        (A ^ 2 * B * x * (B + A * x) ^ (K + 2) +
          3 * ((K : ℝ) + 2) * A ^ 3 * B * x ^ 2 * (B + A * x) ^ (K + 1) +
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * A ^ 4 * B * x ^ 3 *
            (B + A * x) ^ K) := by ring

/-- All-order third index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_cube_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            waitWeight a g k) =
      ((K : ℝ) + 3) *
        (a ^ 2 * x * (1 + a * x) ^ (K + 2) +
          3 * ((K : ℝ) + 2) * a ^ 3 * x ^ 2 * (1 + a * x) ^ (K + 1) +
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 4 * x ^ 3 *
            (1 + a * x) ^ K -
          g ^ 2 * x * (1 + g * x) ^ (K + 2) -
          3 * ((K : ℝ) + 2) * g ^ 3 * x ^ 2 * (1 + g * x) ^ (K + 1) -
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 4 * x ^ 3 *
            (1 + g * x) ^ K) := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 4),
            (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_cube_mul_pow_sum a 1 x K
  have hg := binomial_cube_mul_pow_sum g 1 x K
  have ha' :
      (∑ k ∈ Finset.range (K + 4),
        (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
          a ^ (k + 1) * 1 ^ (K + 3 - k + 1)) =
        ∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            a ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hg' :
      (∑ k ∈ Finset.range (K + 4),
        (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
          g ^ (k + 1) * 1 ^ (K + 3 - k + 1)) =
        ∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            g ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [← ha', ha, ← hg', hg]
  ring

/-- Value of the third index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_cube_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 *
            waitWeight a g k) =
      ((K : ℝ) + 3) *
        (a ^ 2 * (1 + a) ^ (K + 2) +
          3 * ((K : ℝ) + 2) * a ^ 3 * (1 + a) ^ (K + 1) +
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 4 * (1 + a) ^ K -
          g ^ 2 * (1 + g) ^ (K + 2) -
          3 * ((K : ℝ) + 2) * g ^ 3 * (1 + g) ^ (K + 1) -
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 4 * (1 + g) ^ K) := by
  have h := waitWeight_binomial_cube_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order third index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_cube_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 3 - k)) =
      ((K : ℝ) + 3) *
        (a ^ 2 * b * x * (b + a * x) ^ (K + 2) +
          3 * ((K : ℝ) + 2) * a ^ 3 * b * x ^ 2 * (b + a * x) ^ (K + 1) +
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 4 * b * x ^ 3 *
            (b + a * x) ^ K -
          a ^ 2 * h * x * (h + a * x) ^ (K + 2) -
          3 * ((K : ℝ) + 2) * a ^ 3 * h * x ^ 2 * (h + a * x) ^ (K + 1) -
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 4 * h * x ^ 3 *
            (h + a * x) ^ K -
          g ^ 2 * b * x * (b + g * x) ^ (K + 2) -
          3 * ((K : ℝ) + 2) * g ^ 3 * b * x ^ 2 * (b + g * x) ^ (K + 1) -
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 4 * b * x ^ 3 *
            (b + g * x) ^ K +
          g ^ 2 * h * x * (h + g * x) ^ (K + 2) +
          3 * ((K : ℝ) + 2) * g ^ 3 * h * x ^ 2 * (h + g * x) ^ (K + 1) +
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 4 * h * x ^ 3 *
            (h + g * x) ^ K) := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 4),
            (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 3 - k)) =
        ∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 3 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 4),
      (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 3 - k)) =
        (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            a ^ (k + 1) * b ^ (K + 3 - k + 1) -
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            a ^ (k + 1) * h ^ (K + 3 - k + 1) -
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            g ^ (k + 1) * b ^ (K + 3 - k + 1) +
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 * x ^ k *
            g ^ (k + 1) * h ^ (K + 3 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 3 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_cube_mul_pow_sum a b x K,
    binomial_cube_mul_pow_sum a h x K,
    binomial_cube_mul_pow_sum g b x K,
    binomial_cube_mul_pow_sum g h x K]
  ring

/-- Value of the third index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_cube_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 4),
          (Nat.choose (K + 3) k : ℝ) * (k : ℝ) ^ 3 *
            waitWeight a g k * waitWeight b h (K + 3 - k)) =
      ((K : ℝ) + 3) *
        (a ^ 2 * b * (b + a) ^ (K + 2) +
          3 * ((K : ℝ) + 2) * a ^ 3 * b * (b + a) ^ (K + 1) +
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 4 * b * (b + a) ^ K -
          a ^ 2 * h * (h + a) ^ (K + 2) -
          3 * ((K : ℝ) + 2) * a ^ 3 * h * (h + a) ^ (K + 1) -
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * a ^ 4 * h * (h + a) ^ K -
          g ^ 2 * b * (b + g) ^ (K + 2) -
          3 * ((K : ℝ) + 2) * g ^ 3 * b * (b + g) ^ (K + 1) -
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 4 * b * (b + g) ^ K +
          g ^ 2 * h * (h + g) ^ (K + 2) +
          3 * ((K : ℝ) + 2) * g ^ 3 * h * (h + g) ^ (K + 1) +
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * g ^ 4 * h * (h + g) ^ K) := by
  have h := waitWeight_binomial_cross_cube_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightTwelfthMomentAndThirdBinomialIndexMoments
