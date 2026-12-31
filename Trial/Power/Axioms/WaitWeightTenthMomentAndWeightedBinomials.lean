import Trial.Power.Axioms.WaitWeightBinomialConvolutions

/-!
# Tenth wait-weight moment and index-weighted binomial generating identities

This file extends the wait-weight moment development beyond the merged ninth
moment and adds all-order index-weighted binomial generating identities for a
single wait-weight sequence and for cross-convolutions of two independent
sequences.  All identities are division-free and hold for arbitrary real rates.
-/

namespace SafeAgents.TwoRates.WaitWeightTenthMomentAndWeightedBinomials

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits

set_option maxHeartbeats 4000000 in
/-- The exact tenth-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_tenthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 10 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 10 * g ^ t * a ^ (K - t)) =
      g * (a ^ 9 + 1013 * a ^ 8 * g + 47840 * a ^ 7 * g ^ 2 + 455192 * a ^ 6 * g ^ 3 + 1310354 * a ^ 5 * g ^ 4 + 1310354 * a ^ 4 * g ^ 5 + 455192 * a ^ 3 * g ^ 6 + 47840 * a ^ 2 * g ^ 7 + 1013 * a * g ^ 8 + g ^ 9) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          (
          (K : ℝ) ^ 9 * (a ^ 9 - 9 * a ^ 8 * g + 36 * a ^ 7 * g ^ 2 - 84 * a ^ 6 * g ^ 3 + 126 * a ^ 5 * g ^ 4 - 126 * a ^ 4 * g ^ 5 + 84 * a ^ 3 * g ^ 6 - 36 * a ^ 2 * g ^ 7 + 9 * a * g ^ 8 - g ^ 9) +
          (K : ℝ) ^ 8 * (9 * a ^ 9 - 71 * a ^ 8 * g + 244 * a ^ 7 * g ^ 2 - 476 * a ^ 6 * g ^ 3 + 574 * a ^ 5 * g ^ 4 - 434 * a ^ 4 * g ^ 5 + 196 * a ^ 3 * g ^ 6 - 44 * a ^ 2 * g ^ 7 + a * g ^ 8 + g ^ 9) +
          (K : ℝ) ^ 7 * (36 * a ^ 9 - 199 * a ^ 8 * g + 386 * a ^ 7 * g ^ 2 - 154 * a ^ 6 * g ^ 3 - 574 * a ^ 5 * g ^ 4 + 1064 * a ^ 4 * g ^ 5 - 826 * a ^ 3 * g ^ 6 + 314 * a ^ 2 * g ^ 7 - 46 * a * g ^ 8 - g ^ 9) +
          (K : ℝ) ^ 6 * (84 * a ^ 9 - 41 * a ^ 8 * g - 1346 * a ^ 7 * g ^ 2 + 4234 * a ^ 6 * g ^ 3 - 5426 * a ^ 5 * g ^ 4 + 3016 * a ^ 4 * g ^ 5 - 134 * a ^ 3 * g ^ 6 - 554 * a ^ 2 * g ^ 7 + 166 * a * g ^ 8 + g ^ 9) +
          (K : ℝ) ^ 5 * (126 * a ^ 9 + 1301 * a ^ 8 * g - 5794 * a ^ 7 * g ^ 2 + 5426 * a ^ 6 * g ^ 3 + 5426 * a ^ 5 * g ^ 4 - 12676 * a ^ 4 * g ^ 5 + 7274 * a ^ 3 * g ^ 6 - 706 * a ^ 2 * g ^ 7 - 376 * a * g ^ 8 - g ^ 9) +
          (K : ℝ) ^ 4 * (126 * a ^ 9 + 4243 * a ^ 8 * g - 2270 * a ^ 7 * g ^ 2 - 27098 * a ^ 6 * g ^ 3 + 42454 * a ^ 5 * g ^ 4 - 8996 * a ^ 4 * g ^ 5 - 15338 * a ^ 3 * g ^ 6 + 6250 * a ^ 2 * g ^ 7 + 628 * a * g ^ 8 + g ^ 9) +
          (K : ℝ) ^ 3 * (84 * a ^ 9 + 7097 * a ^ 8 * g + 30410 * a ^ 7 * g ^ 2 - 64042 * a ^ 6 * g ^ 3 - 42454 * a ^ 5 * g ^ 4 + 100136 * a ^ 4 * g ^ 5 - 12802 * a ^ 3 * g ^ 6 - 17590 * a ^ 2 * g ^ 7 - 838 * a * g ^ 8 - g ^ 9) +
          (K : ℝ) ^ 2 * (36 * a ^ 9 + 7063 * a ^ 8 * g + 83830 * a ^ 7 * g ^ 2 + 82522 * a ^ 6 * g ^ 3 - 251546 * a ^ 5 * g ^ 4 - 81656 * a ^ 4 * g ^ 5 + 127042 * a ^ 3 * g ^ 6 + 31750 * a ^ 2 * g ^ 7 + 958 * a * g ^ 8 + g ^ 9) +
          (K : ℝ) * (9 * a ^ 9 + 4007 * a ^ 8 * g + 98240 * a ^ 7 * g ^ 2 + 427148 * a ^ 6 * g ^ 3 + 251546 * a ^ 5 * g ^ 4 - 428014 * a ^ 4 * g ^ 5 - 309112 * a ^ 3 * g ^ 6 - 42820 * a ^ 2 * g ^ 7 - 1003 * a * g ^ 8 - g ^ 9) +
          (a ^ 9 + 1013 * a ^ 8 * g + 47840 * a ^ 7 * g ^ 2 + 455192 * a ^ 6 * g ^ 3 + 1310354 * a ^ 5 * g ^ 4 + 1310354 * a ^ 4 * g ^ 5 + 455192 * a ^ 3 * g ^ 6 + 47840 * a ^ 2 * g ^ 7 + 1013 * a * g ^ 8 + g ^ 9)) := by
  induction K with
  | zero =>
      simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 10 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 10 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 10 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 10 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 10 * g ^ (K + 1) := by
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
          (a - g) ^ 10 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 10 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 10 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 10 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      ring

/-- On the diagonal `a = g`, the tenth moment is the classical sum of tenth
powers times `a ^ K`. -/
theorem waitWeight_tenthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 10 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          ((K : ℝ) ^ 2 + (K : ℝ) - 1) *
          (3 * (K : ℝ) ^ 6 + 9 * (K : ℝ) ^ 5 + 2 * (K : ℝ) ^ 4 -
            11 * (K : ℝ) ^ 3 + 3 * (K : ℝ) ^ 2 + 10 * (K : ℝ) - 5) / 66) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 10) =
        (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          ((K : ℝ) ^ 2 + (K : ℝ) - 1) *
          (3 * (K : ℝ) ^ 6 + 9 * (K : ℝ) ^ 5 + 2 * (K : ℝ) ^ 4 -
            11 * (K : ℝ) ^ 3 + 3 * (K : ℝ) ^ 2 + 10 * (K : ℝ) - 5) / 66 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 10 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 10 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Index-weighted binomial generating identities -/

/-- Weighted binomial sum of a geometric power sequence. -/
private theorem binomial_index_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 2),
      (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
        A ^ k * B ^ (K + 1 - k)) =
      ((K : ℝ) + 1) * (A * x) * (B + A * x) ^ K := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 1) 0 : ℝ) * ((0 : ℕ) : ℝ) * x ^ 0 *
          A ^ 0 * B ^ (K + 1 - 0) = 0 := by simp
  rw [hzero, add_zero]
  have hterm : ∀ i ∈ Finset.range (K + 1),
      (Nat.choose (K + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) *
          x ^ (i + 1) * A ^ (i + 1) * B ^ (K + 1 - (i + 1)) =
        ((K : ℝ) + 1) * (A * x) *
          ((Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i)) := by
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose :
        (Nat.choose (K + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          ((K : ℝ) + 1) * (Nat.choose K i : ℝ) := by
      have h := Nat.add_one_mul_choose_eq K i
      exact_mod_cast h.symm
    have hsub : K + 1 - (i + 1) = K - i := by omega
    rw [hsub, hchoose, pow_succ x i, pow_succ A i, mul_pow A x i]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ i ∈ Finset.range (K + 1),
          (Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i)) =
        (B + A * x) ^ K := by
    have hadd := add_pow (A * x) B K
    calc
      (∑ i ∈ Finset.range (K + 1),
          (Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i)) =
          ∑ i ∈ Finset.range (K + 1),
            (A * x) ^ i * B ^ (K - i) * (Nat.choose K i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = (A * x + B) ^ K := by rw [← hadd]
      _ = (B + A * x) ^ K := by rw [add_comm (A * x) B]
  calc
    (∑ i ∈ Finset.range (K + 1),
        ((K : ℝ) + 1) * (A * x) *
          ((Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i))) =
        ((K : ℝ) + 1) * (A * x) *
          ∑ i ∈ Finset.range (K + 1),
            ((Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 1) * (A * x) * (B + A * x) ^ K := by rw [hbin]

/-- Weighted binomial sum with an extra shifted power on both rates. -/
private theorem binomial_index_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 2),
      (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
        A ^ (k + 1) * B ^ (K + 1 - k + 1)) =
      ((K : ℝ) + 1) * A ^ 2 * B * x * (B + A * x) ^ K := by
  have hfac : ∀ k ∈ Finset.range (K + 2),
      (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
          A ^ (k + 1) * B ^ (K + 1 - k + 1) =
        A * B *
          ((Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            A ^ k * B ^ (K + 1 - k)) := by
    intro k hk
    have hk' : k ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 1 - k + 1 = (K + 1 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 1 - k)]
    ring
  calc
    (∑ k ∈ Finset.range (K + 2),
        (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
          A ^ (k + 1) * B ^ (K + 1 - k + 1)) =
        ∑ k ∈ Finset.range (K + 2),
          A * B *
            ((Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
              A ^ k * B ^ (K + 1 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B *
          ∑ k ∈ Finset.range (K + 2),
            ((Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
              A ^ k * B ^ (K + 1 - k)) := by
      rw [Finset.mul_sum]
    _ = A * B * (((K : ℝ) + 1) * (A * x) * (B + A * x) ^ K) := by
      rw [binomial_index_pow_sum]
    _ = ((K : ℝ) + 1) * A ^ 2 * B * x * (B + A * x) ^ K := by ring

/-- All-order index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            waitWeight a g k * waitWeight b h (K + 1 - k)) =
      ((K : ℝ) + 1) * x *
        (a ^ 2 * b * (b + a * x) ^ K -
          a ^ 2 * h * (h + a * x) ^ K -
          g ^ 2 * b * (b + g * x) ^ K +
          g ^ 2 * h * (h + g * x) ^ K) := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 2),
            (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
              waitWeight a g k * waitWeight b h (K + 1 - k)) =
        ∑ k ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 1 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 2),
      (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 1 - k)) =
        (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            a ^ (k + 1) * b ^ (K + 1 - k + 1) -
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            a ^ (k + 1) * h ^ (K + 1 - k + 1) -
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            g ^ (k + 1) * b ^ (K + 1 - k + 1) +
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            g ^ (k + 1) * h ^ (K + 1 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 1 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_index_mul_pow_sum a b x K,
    binomial_index_mul_pow_sum a h x K,
    binomial_index_mul_pow_sum g b x K,
    binomial_index_mul_pow_sum g h x K]
  ring

/-- All-order index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            waitWeight a g k) =
      ((K : ℝ) + 1) * x *
        (a ^ 2 * (1 + a * x) ^ K - g ^ 2 * (1 + g * x) ^ K) := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 2),
            (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 2),
      (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_index_mul_pow_sum a 1 x K
  have hg := binomial_index_mul_pow_sum g 1 x K
  have ha' :
      (∑ k ∈ Finset.range (K + 2),
        (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
          a ^ (k + 1) * 1 ^ (K + 1 - k + 1)) =
        ∑ k ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            a ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hg' :
      (∑ k ∈ Finset.range (K + 2),
        (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
          g ^ (k + 1) * 1 ^ (K + 1 - k + 1)) =
        ∑ k ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
            g ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [← ha', ha, ← hg', hg]
  ring

/-- Value of the index-weighted binomial transform at `x = 1` for a single
wait-weight sequence. -/
theorem waitWeight_binomial_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) *
            waitWeight a g k) =
      ((K : ℝ) + 1) *
        (a ^ 2 * (1 + a) ^ K - g ^ 2 * (1 + g) ^ K) := by
  have h := waitWeight_binomial_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- Value of the index-weighted binomial transform at `x = 1` for the
cross-convolution of two wait-weight sequences. -/
theorem waitWeight_binomial_cross_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 2),
          (Nat.choose (K + 1) k : ℝ) * (k : ℝ) *
            waitWeight a g k * waitWeight b h (K + 1 - k)) =
      ((K : ℝ) + 1) *
        (a ^ 2 * b * (b + a) ^ K -
          a ^ 2 * h * (h + a) ^ K -
          g ^ 2 * b * (b + g) ^ K +
          g ^ 2 * h * (h + g) ^ K) := by
  have h := waitWeight_binomial_cross_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightTenthMomentAndWeightedBinomials
