import Trial.Power.Axioms.WaitWeightFourteenthMomentAndFifthBinomialIndexMoments

/-!
# Fifteenth wait-weight moment and sixth index-weighted binomial moments

This file proves the exact division-free fifteenth wait-weight moment, its
correction-polynomial recursion and diagonal Faulhaber form. It also proves
all-order sixth index-weighted binomial generating identities for a single
wait-weight sequence and for cross-convolutions, with `x = 1` specialisations.

The binomial development uses one general falling-factorial summation lemma;
the sixth power is expanded with Stirling coefficients `1, 31, 90, 65, 15, 1`.
All identities hold for arbitrary real rates and every horizon.
-/

namespace SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits

/-! ## Fifteenth moment -/

/-- The Eulerian polynomial in the fifteenth-moment identity. -/
noncomputable def waitWeightFifteenthP (a g : ℝ) : ℝ :=
  a^14 + 32752 * a^13 * g + 13824739 * a^12 * g^2 + 848090912 * a^11 * g^3 + 15041229521 * a^10 * g^4 + 102776998928 * a^9 * g^5 + 311387598411 * a^8 * g^6 + 447538817472 * a^7 * g^7 + 311387598411 * a^6 * g^8 + 102776998928 * a^5 * g^9 + 15041229521 * a^4 * g^10 + 848090912 * a^3 * g^11 + 13824739 * a^2 * g^12 + 32752 * a * g^13 + g^14

set_option maxHeartbeats 1600000000 in
/-- The polynomial `Q` in the fifteenth-moment identity. -/
noncomputable def waitWeightFifteenthQ (a g : ℝ) (K : ℕ) : ℝ :=
  waitWeightFifteenthP a g
  + (K : ℝ) ^1 * (a - g) ^1 * (14 * a^13 + 212797 * a^12 * g + 54447768 * a^11 * g^2 + 2182518646 * a^10 * g^3 + 25717421750 * a^9 * g^4 + 115589365767 * a^8 * g^5 + 223769408736 * a^7 * g^6 + 195798232644 * a^6 * g^7 + 77059577178 * a^5 * g^8 + 12858710875 * a^4 * g^9 + 793643144 * a^3 * g^10 + 13611942 * a^2 * g^11 + 32738 * a * g^12 + g^13)
  + (K : ℝ) ^2 * (a - g) ^2 * (91 * a^12 + 645984 * a^11 * g + 101569446 * a^10 * g^2 + 2700063050 * a^9 * g^3 + 21427202475 * a^8 * g^4 + 63928095048 * a^7 * g^5 + 79051746732 * a^6 * g^6 + 41343772428 * a^5 * g^7 + 8728756425 * a^4 * g^8 + 651057800 * a^3 * g^9 + 12785886 * a^2 * g^10 + 32634 * a * g^11 + g^12)
  + (K : ℝ) ^3 * (a - g) ^3 * (364 * a^11 + 1212145 * a^10 * g + 117256004 * a^9 * g^2 + 2052589629 * a^8 * g^3 + 10800292824 * a^7 * g^4 + 20815287906 * a^6 * g^5 + 15706631304 * a^5 * g^6 + 4537764546 * a^4 * g^7 + 444404796 * a^3 * g^8 + 10960301 * a^2 * g^9 + 32180 * a * g^10 + g^11)
  + (K : ℝ) ^4 * (a - g) ^4 * (1001 * a^10 + 1567996 * a^9 * g + 92661497 * a^8 * g^2 + 1047832988 * a^7 * g^3 + 3540065774 * a^6 * g^4 + 4188376388 * a^5 * g^5 + 1774270694 * a^4 * g^6 + 244267268 * a^3 * g^7 + 8211977 * a^2 * g^8 + 30816 * a * g^9 + g^10)
  + (K : ℝ) ^5 * (a - g) ^5 * (2002 * a^9 + 1476045 * a^8 * g + 52478068 * a^7 * g^2 + 371586656 * a^6 * g^3 + 766513944 * a^5 * g^4 + 513130618 * a^4 * g^5 + 105801500 * a^3 * g^6 + 5197752 * a^2 * g^7 + 27814 * a * g^8 + g^9)
  + (K : ℝ) ^6 * (a - g) ^6 * (3003 * a^8 + 1039468 * a^7 * g + 21674440 * a^6 * g^2 + 91698954 * a^5 * g^3 + 106915960 * a^4 * g^4 + 35396512 * a^3 * g^5 + 2708052 * a^2 * g^6 + 22810 * a * g^7 + g^8)
  + (K : ℝ) ^7 * (a - g) ^7 * (3432 * a^7 + 553409 * a^6 * g + 6504424 * a^5 * g^2 + 15313735 * a^4 * g^3 + 8906040 * a^3 * g^4 + 1134983 * a^2 * g^5 + 16376 * a * g^6 + g^7)
  + (K : ℝ) ^8 * (a - g) ^8 * (3003 * a^6 + 221794 * a^5 * g + 1381455 * a^4 * g^2 + 1614680 * a^3 * g^3 + 372725 * a^2 * g^4 + 9942 * a * g^5 + g^6)
  + (K : ℝ) ^9 * (a - g) ^9 * (2002 * a^5 + 65493 * a^4 * g + 195548 * a^3 * g^2 + 92378 * a^2 * g^3 + 4938 * a * g^4 + g^5)
  + (K : ℝ) ^10 * (a - g) ^10 * (1001 * a^4 + 13586 * a^3 * g + 16236 * a^2 * g^2 + 1936 * a * g^3 + g^4)
  + (K : ℝ) ^11 * (a - g) ^11 * (364 * a^3 + 1793 * a^2 * g + 572 * a * g^2 + g^3)
  + (K : ℝ) ^12 * (a - g) ^12 * (91 * a^2 + 118 * a * g + g^2)
  + (K : ℝ) ^13 * (a - g) ^13 * (14 * a + g)
  + (K : ℝ) ^14 * (a - g) ^14

set_option maxHeartbeats 1600000000 in
/-- Recursion satisfied by the fifteenth-moment correction polynomial `Q`. -/
theorem waitWeightFifteenthQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightFifteenthQ a g (K + 1) =
      g * waitWeightFifteenthP a g +
        a * ((K : ℝ) + 1) * waitWeightFifteenthQ a g K -
          (a - g) ^ 15 * ((K : ℝ) + 1) ^ 15 := by
  simp only [waitWeightFifteenthQ, waitWeightFifteenthP]
  push_cast
  ring

set_option maxHeartbeats 800000000 in
/-- The exact fifteenth-moment identity for wait weights. No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_fifteenthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 15 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 15 * g ^ t * a ^ (K - t)) =
      g * waitWeightFifteenthP a g * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightFifteenthQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightFifteenthQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 15 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 15 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 15 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 15 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 15 * g ^ (K + 1) := by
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
          (a - g) ^ 15 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 15 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 15 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 15 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightFifteenthQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightFifteenthQ a g (K + 1) =
          g ^ (K + 1) * (g * waitWeightFifteenthP a g) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightFifteenthQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 15 * ((K : ℝ) + 1) ^ 15) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightFifteenthQ a g (K + 1) =
              g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                waitWeightFifteenthQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * waitWeightFifteenthP a g +
                a * ((K : ℝ) + 1) * waitWeightFifteenthQ a g K -
                  (a - g) ^ 15 * ((K : ℝ) + 1) ^ 15) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 16000000 in
/-- On the diagonal `a = g`, the fifteenth moment is the classical sum of
fifteenth powers times `a ^ K`. -/
theorem waitWeight_fifteenthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 15 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (3 * (K : ℝ) ^ 12 + 18 * (K : ℝ) ^ 11 + 21 * (K : ℝ) ^ 10 -
            60 * (K : ℝ) ^ 9 - 83 * (K : ℝ) ^ 8 + 226 * (K : ℝ) ^ 7 +
            203 * (K : ℝ) ^ 6 - 632 * (K : ℝ) ^ 5 - 226 * (K : ℝ) ^ 4 +
            1084 * (K : ℝ) ^ 3 - 122 * (K : ℝ) ^ 2 - 840 * (K : ℝ) + 420) / 48) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 15) =
        (K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (3 * (K : ℝ) ^ 12 + 18 * (K : ℝ) ^ 11 + 21 * (K : ℝ) ^ 10 -
            60 * (K : ℝ) ^ 9 - 83 * (K : ℝ) ^ 8 + 226 * (K : ℝ) ^ 7 +
            203 * (K : ℝ) ^ 6 - 632 * (K : ℝ) ^ 5 - 226 * (K : ℝ) ^ 4 +
            1084 * (K : ℝ) ^ 3 - 122 * (K : ℝ) ^ 2 - 840 * (K : ℝ) + 420) / 48 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 15 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 15 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Sixth index-weighted binomial generating identities -/

noncomputable def binomialFalling (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => x * binomialFalling (x - 1) r

set_option maxHeartbeats 4000000 in
theorem binomial_falling_pow_sum (A B x : ℝ) (N r : ℕ) (hr : r ≤ N) :
    (∑ k ∈ Finset.range (N + 1),
      (Nat.choose N k : ℝ) * binomialFalling (k : ℝ) r *
        (A * x) ^ k * B ^ (N - k)) =
      binomialFalling (N : ℝ) r * (A * x) ^ r * (B + A * x) ^ (N - r) := by
  induction r generalizing N with
  | zero =>
      simp only [binomialFalling, pow_zero, Nat.sub_zero, mul_one, one_mul]
      have hadd := add_pow (A * x) B N
      calc
        (∑ k ∈ Finset.range (N + 1),
            (Nat.choose N k : ℝ) * (A * x) ^ k * B ^ (N - k)) =
            ∑ k ∈ Finset.range (N + 1),
              (A * x) ^ k * B ^ (N - k) * (Nat.choose N k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        _ = (A * x + B) ^ N := by rw [← hadd]
        _ = (B + A * x) ^ N := by rw [add_comm (A * x) B]
  | succ r ih =>
      have hN : 0 < N := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
      simp only [Nat.succ_eq_add_one] at *
      have hrn : r ≤ n := by omega
      rw [Finset.sum_range_succ']
      have hzero :
          (Nat.choose (n + 1) 0 : ℝ) * binomialFalling ((0 : ℕ) : ℝ) (r + 1) *
            (A * x) ^ 0 * B ^ (n + 1 - 0) = 0 := by
        simp [binomialFalling]
      rw [hzero, add_zero]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℝ) * binomialFalling ((k + 1 : ℕ) : ℝ) (r + 1) *
              (A * x) ^ (k + 1) * B ^ (n + 1 - (k + 1)) =
            ((n : ℝ) + 1) * (A * x) *
              ((Nat.choose n k : ℝ) * binomialFalling (k : ℝ) r *
                (A * x) ^ k * B ^ (n - k)) := by
        intro k hk
        have hnat : Nat.choose (n + 1) (k + 1) * (k + 1) =
            (n + 1) * Nat.choose n k := (Nat.add_one_mul_choose_eq n k).symm
        have hchoose :
            (Nat.choose (n + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
              ((n : ℝ) + 1) * (Nat.choose n k : ℝ) := by
          exact_mod_cast hnat
        have hfall : binomialFalling ((k + 1 : ℕ) : ℝ) (r + 1) =
            ((k + 1 : ℕ) : ℝ) * binomialFalling (k : ℝ) r := by
          simp only [binomialFalling]
          congr 2
          push_cast
          ring
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hfall, hsub, pow_succ]
        calc
          (Nat.choose (n + 1) (k + 1) : ℝ) *
              (((k + 1 : ℕ) : ℝ) * binomialFalling (k : ℝ) r) *
              ((A * x) ^ k * (A * x)) * B ^ (n - k) =
              ((Nat.choose (n + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                (binomialFalling (k : ℝ) r * (A * x) ^ k * B ^ (n - k)) *
                (A * x) := by ring
          _ = (((n : ℝ) + 1) * (Nat.choose n k : ℝ)) *
                (binomialFalling (k : ℝ) r * (A * x) ^ k * B ^ (n - k)) *
                (A * x) := by rw [hchoose]
          _ = ((n : ℝ) + 1) * (A * x) *
              ((Nat.choose n k : ℝ) * binomialFalling (k : ℝ) r *
                (A * x) ^ k * B ^ (n - k)) := by ring
      rw [Finset.sum_congr rfl hterm]
      calc
        (∑ k ∈ Finset.range (n + 1),
            ((n : ℝ) + 1) * (A * x) *
              ((Nat.choose n k : ℝ) * binomialFalling (k : ℝ) r *
                (A * x) ^ k * B ^ (n - k))) =
            ((n : ℝ) + 1) * (A * x) *
              ∑ k ∈ Finset.range (n + 1),
                ((Nat.choose n k : ℝ) * binomialFalling (k : ℝ) r *
                  (A * x) ^ k * B ^ (n - k)) := by
          rw [Finset.mul_sum]
        _ = ((n : ℝ) + 1) * (A * x) *
              (binomialFalling (n : ℝ) r * (A * x) ^ r *
                (B + A * x) ^ (n - r)) := by rw [ih n hrn]
        _ = binomialFalling ((n + 1 : ℕ) : ℝ) (r + 1) * (A * x) ^ (r + 1) *
              (B + A * x) ^ (n + 1 - (r + 1)) := by
          simp only [binomialFalling]
          have hcast : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by
            push_cast
            ring
          rw [hcast]
          have hsub : n + 1 - (r + 1) = n - r := by omega
          rw [hsub, pow_succ]
          push_cast
          ring

set_option maxHeartbeats 8000000 in
theorem binomial_sixth_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6 + 1),
      (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 *
        (A * x) ^ k * B ^ (K + 6 - k)) =
      ((K : ℝ) + 6) *
        ((A * x) * (B + A * x) ^ (K + 5) +
          31 * ((K : ℝ) + 5) * (A * x) ^ 2 * (B + A * x) ^ (K + 4) +
          90 * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 3 *
            (B + A * x) ^ (K + 3) +
          65 * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
            (A * x) ^ 4 * (B + A * x) ^ (K + 2) +
          15 * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
            ((K : ℝ) + 2) * (A * x) ^ 5 * (B + A * x) ^ (K + 1) +
          ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
            ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 6 *
            (B + A * x) ^ K) := by
  have h1 := binomial_falling_pow_sum A B x (K + 6) 1 (by omega)
  have h2 := binomial_falling_pow_sum A B x (K + 6) 2 (by omega)
  have h3 := binomial_falling_pow_sum A B x (K + 6) 3 (by omega)
  have h4 := binomial_falling_pow_sum A B x (K + 6) 4 (by omega)
  have h5 := binomial_falling_pow_sum A B x (K + 6) 5 (by omega)
  have h6 := binomial_falling_pow_sum A B x (K + 6) 6 (by omega)
  have e1 : K + 6 - 1 = K + 5 := by omega
  have e2 : K + 6 - 2 = K + 4 := by omega
  have e3 : K + 6 - 3 = K + 3 := by omega
  have e4 : K + 6 - 4 = K + 2 := by omega
  have e5 : K + 6 - 5 = K + 1 := by omega
  have e6 : K + 6 - 6 = K := by omega
  calc
    (∑ k ∈ Finset.range (K + 6 + 1),
        (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 *
          (A * x) ^ k * B ^ (K + 6 - k)) =
        (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * binomialFalling (k : ℝ) 6 *
            (A * x) ^ k * B ^ (K + 6 - k)) +
        15 * (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * binomialFalling (k : ℝ) 5 *
            (A * x) ^ k * B ^ (K + 6 - k)) +
        65 * (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * binomialFalling (k : ℝ) 4 *
            (A * x) ^ k * B ^ (K + 6 - k)) +
        90 * (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * binomialFalling (k : ℝ) 3 *
            (A * x) ^ k * B ^ (K + 6 - k)) +
        31 * (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * binomialFalling (k : ℝ) 2 *
            (A * x) ^ k * B ^ (K + 6 - k)) +
        (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * binomialFalling (k : ℝ) 1 *
            (A * x) ^ k * B ^ (K + 6 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [binomialFalling]
      ring
    _ = binomialFalling ((K + 6 : ℕ) : ℝ) 6 * (A * x) ^ 6 * (B + A * x) ^ (K + 6 - 6) +
        15 * (binomialFalling ((K + 6 : ℕ) : ℝ) 5 * (A * x) ^ 5 *
          (B + A * x) ^ (K + 6 - 5)) +
        65 * (binomialFalling ((K + 6 : ℕ) : ℝ) 4 * (A * x) ^ 4 *
          (B + A * x) ^ (K + 6 - 4)) +
        90 * (binomialFalling ((K + 6 : ℕ) : ℝ) 3 * (A * x) ^ 3 *
          (B + A * x) ^ (K + 6 - 3)) +
        31 * (binomialFalling ((K + 6 : ℕ) : ℝ) 2 * (A * x) ^ 2 *
          (B + A * x) ^ (K + 6 - 2)) +
        (binomialFalling ((K + 6 : ℕ) : ℝ) 1 * (A * x) ^ 1 *
          (B + A * x) ^ (K + 6 - 1)) := by
      rw [h6, h5, h4, h3, h2, h1]
    _ = _ := by
      simp only [binomialFalling]
      rw [e1, e2, e3, e4, e5, e6]
      push_cast
      ring

/-- Explicit closed form for the sixth index-weighted geometric binomial sum,
including the extra shifted power on both rates. -/
noncomputable def waitWeightSixthBinomialClosedForm (A B x : ℝ) (K : ℕ) : ℝ :=
  A * B * (((K : ℝ) + 6) *
    ((A * x) * (B + A * x) ^ (K + 5) +
      31 * ((K : ℝ) + 5) * (A * x) ^ 2 * (B + A * x) ^ (K + 4) +
      90 * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 3 *
        (B + A * x) ^ (K + 3) +
      65 * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
        (A * x) ^ 4 * (B + A * x) ^ (K + 2) +
      15 * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
        ((K : ℝ) + 2) * (A * x) ^ 5 * (B + A * x) ^ (K + 1) +
      ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) *
        ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 6 *
        (B + A * x) ^ K))

/-- Sixth index-weighted binomial sum with an extra shifted power on both rates. -/
theorem binomial_sixth_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 6 + 1),
      (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
        A ^ (k + 1) * B ^ (K + 6 - k + 1)) =
      waitWeightSixthBinomialClosedForm A B x K := by
  have hfac : ∀ k ∈ Finset.range (K + 6 + 1),
      (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
          A ^ (k + 1) * B ^ (K + 6 - k + 1) =
        A * B * ((Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 *
          (A * x) ^ k * B ^ (K + 6 - k)) := by
    intro k hk
    have hk' : k ≤ K + 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 6 - k + 1 = (K + 6 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 6 - k), mul_pow A x k]
    ring
  calc
    (∑ k ∈ Finset.range (K + 6 + 1),
        (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
          A ^ (k + 1) * B ^ (K + 6 - k + 1)) =
        ∑ k ∈ Finset.range (K + 6 + 1),
          A * B * ((Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 *
            (A * x) ^ k * B ^ (K + 6 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 6 + 1),
          ((Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 *
            (A * x) ^ k * B ^ (K + 6 - k)) := by
      rw [Finset.mul_sum]
    _ = waitWeightSixthBinomialClosedForm A B x K := by
      rw [waitWeightSixthBinomialClosedForm, binomial_sixth_pow_sum]

/-- All-order sixth index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_sextic_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
            waitWeight a g k) =
      waitWeightSixthBinomialClosedForm a 1 x K -
        waitWeightSixthBinomialClosedForm g 1 x K := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 6 + 1),
            (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 6 + 1),
      (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_sixth_mul_pow_sum a 1 x K
  have hg := binomial_sixth_mul_pow_sum g 1 x K
  simp only [one_pow, mul_one] at ha hg
  rw [ha, hg]

/-- Value of the sixth index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_sextic_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 *
            waitWeight a g k) =
      waitWeightSixthBinomialClosedForm a 1 1 K -
        waitWeightSixthBinomialClosedForm g 1 1 K := by
  have h := waitWeight_binomial_sextic_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order sixth index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_sextic_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 6 - k)) =
      waitWeightSixthBinomialClosedForm a b x K -
        waitWeightSixthBinomialClosedForm a h x K -
        waitWeightSixthBinomialClosedForm g b x K +
        waitWeightSixthBinomialClosedForm g h x K := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 6 + 1),
            (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 6 - k)) =
        ∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 6 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 6 + 1),
      (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 6 - k)) =
        (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
            a ^ (k + 1) * b ^ (K + 6 - k + 1) -
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
            a ^ (k + 1) * h ^ (K + 6 - k + 1) -
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
            g ^ (k + 1) * b ^ (K + 6 - k + 1) +
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 * x ^ k *
            g ^ (k + 1) * h ^ (K + 6 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 6 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_sixth_mul_pow_sum a b x K,
    binomial_sixth_mul_pow_sum a h x K,
    binomial_sixth_mul_pow_sum g b x K,
    binomial_sixth_mul_pow_sum g h x K]

/-- Value of the sixth index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_sextic_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 6 + 1),
          (Nat.choose (K + 6) k : ℝ) * (k : ℝ) ^ 6 *
            waitWeight a g k * waitWeight b h (K + 6 - k)) =
      waitWeightSixthBinomialClosedForm a b 1 K -
        waitWeightSixthBinomialClosedForm a h 1 K -
        waitWeightSixthBinomialClosedForm g b 1 K +
        waitWeightSixthBinomialClosedForm g h 1 K := by
  have h := waitWeight_binomial_cross_sextic_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments
