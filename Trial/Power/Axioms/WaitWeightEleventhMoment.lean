import Trial.Power.Axioms.WaitWeightTenthMomentAndWeightedBinomials

/-!
# Eleventh wait-weight moment

This file extends the merged wait-weight moment development beyond the tenth
moment.

* `waitWeightEleventhQ`: the explicit polynomial multiplying `g ^ (K + 1) * (K + 1)`
  in the eleventh-moment identity;
* `waitWeight_eleventhMoment` and `waitWeight_eleventhMoment_diag`: the exact
  eleventh-moment identity for arbitrary real rates and its diagonal
  Faulhaber closed form;

All identities are division-free and hold for arbitrary real rates and every
horizon `K`.
-/

namespace SafeAgents.TwoRates.WaitWeightEleventhMoment

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightTenthMomentAndWeightedBinomials

/-! ## Eleventh moment -/

/-- The polynomial `Q` in the eleventh-moment identity. -/
noncomputable def waitWeightEleventhQ (a g : ℝ) (K : ℕ) : ℝ :=
  (a^10 + 2036 * a^9 * g + 152637 * a^8 * g^2 + 2203488 * a^7 * g^3 + 9738114 * a^6 * g^4 + 15724248 * a^5 * g^5 + 9738114 * a^4 * g^6 + 2203488 * a^3 * g^7 + 152637 * a^2 * g^8 + 2036 * a * g^9 + g^10)
  + (K : ℝ) * (a - g) * (10 * a^9 + 9117 * a^8 * g + 382720 * a^7 * g^2 + 3186344 * a^6 * g^3 + 7862124 * a^5 * g^4 + 6551770 * a^4 * g^5 + 1820768 * a^3 * g^6 + 143520 * a^2 * g^7 + 2026 * a * g^8 + g^9)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (45 * a^8 + 18538 * a^7 * g + 439258 * a^6 * g^2 + 2105784 * a^5 * g^3 + 2834110 * a^4 * g^4 + 1135210 * a^3 * g^5 + 117882 * a^2 * g^6 + 1972 * a * g^7 + g^8)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (120 * a^7 + 22337 * a^6 * g + 291424 * a^5 * g^2 + 762775 * a^4 * g^3 + 505800 * a^3 * g^4 + 78935 * a^2 * g^5 + 1808 * a * g^6 + g^7)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (210 * a^6 + 17473 * a^5 * g + 119079 * a^4 * g^2 + 153584 * a^3 * g^3 + 40814 * a^2 * g^4 + 1479 * a * g^5 + g^6)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (252 * a^5 + 9113 * a^4 * g + 29558 * a^3 * g^2 + 15498 * a^2 * g^3 + 1018 * a * g^4 + g^5)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (210 * a^4 + 3109 * a^3 * g + 4043 * a^2 * g^2 + 557 * a * g^3 + g^4)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (120 * a^3 + 641 * a^2 * g + 228 * a * g^2 + g^3)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (45 * a^2 + 64 * a * g + g^2)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (10 * a + g)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (1)

/-- Recursion satisfied by the eleventh-moment correction polynomial `Q`. -/
theorem waitWeightEleventhQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightEleventhQ a g (K + 1) =
      g * (a^10 + 2036 * a^9 * g + 152637 * a^8 * g^2 + 2203488 * a^7 * g^3 + 9738114 * a^6 * g^4 + 15724248 * a^5 * g^5 + 9738114 * a^4 * g^6 + 2203488 * a^3 * g^7 + 152637 * a^2 * g^8 + 2036 * a * g^9 + g^10) +
        a * ((K : ℝ) + 1) * waitWeightEleventhQ a g K -
          (a - g) ^ 11 * ((K : ℝ) + 1) ^ 11 := by
  simp only [waitWeightEleventhQ]
  push_cast
  ring

set_option maxHeartbeats 8000000 in
/-- The exact eleventh-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_eleventhMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 11 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 11 * g ^ t * a ^ (K - t)) =
      g * (a^10 + 2036 * a^9 * g + 152637 * a^8 * g^2 + 2203488 * a^7 * g^3 + 9738114 * a^6 * g^4 + 15724248 * a^5 * g^5 + 9738114 * a^4 * g^6 + 2203488 * a^3 * g^7 + 152637 * a^2 * g^8 + 2036 * a * g^9 + g^10) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightEleventhQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightEleventhQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 11 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 11 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 11 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 11 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 11 * g ^ (K + 1) := by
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
          (a - g) ^ 11 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 11 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 11 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 11 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightEleventhQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightEleventhQ a g (K + 1) =
          g ^ (K + 1) * (g * (a^10 + 2036 * a^9 * g + 152637 * a^8 * g^2 + 2203488 * a^7 * g^3 + 9738114 * a^6 * g^4 + 15724248 * a^5 * g^5 + 9738114 * a^4 * g^6 + 2203488 * a^3 * g^7 + 152637 * a^2 * g^8 + 2036 * a * g^9 + g^10)) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightEleventhQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 11 * ((K : ℝ) + 1) ^ 11) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightEleventhQ a g (K + 1)
              = g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                  waitWeightEleventhQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * (a^10 + 2036 * a^9 * g + 152637 * a^8 * g^2 + 2203488 * a^7 * g^3 + 9738114 * a^6 * g^4 + 15724248 * a^5 * g^5 + 9738114 * a^4 * g^6 + 2203488 * a^3 * g^7 + 152637 * a^2 * g^8 + 2036 * a * g^9 + g^10) +
                a * ((K : ℝ) + 1) * waitWeightEleventhQ a g K -
                  (a - g) ^ 11 * ((K : ℝ) + 1) ^ 11) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

/-- On the diagonal `a = g`, the eleventh moment is the classical sum of
eleventh powers times `a ^ K`. -/
theorem waitWeight_eleventhMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 11 * a ^ t * a ^ (K - t)) =
      (((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (2 * (K : ℝ) ^ 8 + 8 * (K : ℝ) ^ 7 + 4 * (K : ℝ) ^ 6 -
            16 * (K : ℝ) ^ 5 - 5 * (K : ℝ) ^ 4 + 26 * (K : ℝ) ^ 3 -
            3 * (K : ℝ) ^ 2 - 20 * (K : ℝ) + 10) / 24)) *
        a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 11) =
      (K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (2 * (K : ℝ) ^ 8 + 8 * (K : ℝ) ^ 7 + 4 * (K : ℝ) ^ 6 -
            16 * (K : ℝ) ^ 5 - 5 * (K : ℝ) ^ 4 + 26 * (K : ℝ) ^ 3 -
            3 * (K : ℝ) ^ 2 - 20 * (K : ℝ) + 10) / 24 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 11 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 11 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

end SafeAgents.TwoRates.WaitWeightEleventhMoment
