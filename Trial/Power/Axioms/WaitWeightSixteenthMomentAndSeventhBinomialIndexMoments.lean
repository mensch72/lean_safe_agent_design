import Trial.Power.Axioms.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments

/-!
# Sixteenth wait-weight moment and seventh index-weighted binomial moments

This file proves the exact division-free sixteenth wait-weight moment, its
correction-polynomial recursion and diagonal Faulhaber form. It also proves
all-order seventh index-weighted binomial generating identities for a single
wait-weight sequence and for cross-convolutions, with `x = 1` specialisations.

The binomial development reuses the general falling-factorial summation lemma
from the fifteenth-moment file and expands the seventh power with Stirling
coefficients `1, 63, 301, 350, 140, 21, 1`. All identities hold for arbitrary
real rates and every horizon.
-/

namespace SafeAgents.TwoRates.WaitWeightSixteenthMomentAndSeventhBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments

/-! ## Sixteenth moment -/

/-- The Eulerian polynomial in the sixteenth-moment identity. -/
noncomputable def waitWeightSixteenthP (a g : ℝ) : ℝ :=
a^15 + 65519 * a^14 * g + 41932745 * a^13 * g^2 + 3572085255 * a^12 * g^3 + 85383238549 * a^11 * g^4 + 782115518299 * a^10 * g^5 + 3207483178157 * a^9 * g^6 + 6382798925475 * a^8 * g^7 + 6382798925475 * a^7 * g^8 + 3207483178157 * a^6 * g^9 + 782115518299 * a^5 * g^10 + 85383238549 * a^4 * g^11 + 3572085255 * a^3 * g^12 + 41932745 * a^2 * g^13 + 65519 * a * g^14 + g^15

set_option maxHeartbeats 1600000000 in
/-- The polynomial `Q` in the sixteenth-moment identity. -/
noncomputable def waitWeightSixteenthQ (a g : ℝ) (K : ℕ) : ℝ :=
  waitWeightSixteenthP a g
  + (K : ℝ) ^1 * (a - g) ^1 * (15 * a^14 + 458528 * a^13 * g + 179721607 * a^12 * g^2 + 10177090944 * a^11 * g^3 + 165453524731 * a^10 * g^4 + 1027769989280 * a^9 * g^5 + 2802488385699 * a^8 * g^6 + 3580310539776 * a^7 * g^7 + 2179713188877 * a^6 * g^8 + 616661993568 * a^5 * g^9 + 75206147605 * a^4 * g^10 + 3392363648 * a^3 * g^11 + 41474217 * a^2 * g^12 + 65504 * a * g^13 + g^14)
  + (K : ℝ) ^2 * (a - g) ^2 * (105 * a^13 + 1505857 * a^12 * g + 366261930 * a^11 * g^2 + 13998465306 * a^10 * g^3 + 157154001575 * a^9 * g^4 + 670575555855 * a^8 * g^5 + 1224628301196 * a^7 * g^6 + 1000858892460 * a^6 * g^7 + 362337247143 * a^5 * g^8 + 54284314575 * a^4 * g^9 + 2887461290 * a^3 * g^10 + 39575322 * a^2 * g^11 + 65385 * a * g^12 + g^13)
  + (K : ℝ) ^3 * (a - g) ^3 * (455 * a^12 + 3074278 * a^11 * g + 465458908 * a^10 * g^2 + 11965725602 * a^9 * g^3 + 91849383627 * a^8 * g^4 + 264421872252 * a^7 * g^5 + 313889893296 * a^6 * g^6 + 156179045316 * a^5 * g^7 + 30879457773 * a^4 * g^8 + 2093875198 * a^3 * g^9 + 35060468 * a^2 * g^10 + 64826 * a * g^11 + g^12)
  + (K : ℝ) ^4 * (a - g) ^4 * (1365 * a^11 + 4358147 * a^10 * g + 409352459 * a^9 * g^2 + 6985213557 * a^8 * g^3 + 35835452610 * a^7 * g^4 + 67185940878 * a^6 * g^5 + 49068408102 * a^5 * g^6 + 13588985466 * a^4 * g^7 + 1251114393 * a^3 * g^8 + 27692415 * a^2 * g^9 + 63007 * a * g^10 + g^11)
  + (K : ℝ) ^5 * (a - g) ^5 * (3003 * a^10 + 4538104 * a^9 * g + 261904061 * a^8 * g^2 + 2901526088 * a^7 * g^3 + 9602155430 * a^6 * g^4 + 11099729816 * a^5 * g^5 + 4567403666 * a^4 * g^6 + 603253784 * a^3 * g^7 + 18857807 * a^2 * g^8 + 58640 * a * g^9 + g^10)
  + (K : ℝ) ^6 * (a - g) ^6 * (5005 * a^9 + 3579005 * a^8 * g + 124777664 * a^7 * g^2 + 868429112 * a^6 * g^3 + 1759588514 * a^5 * g^4 + 1153173530 * a^4 * g^5 + 230947400 * a^3 * g^6 + 10796336 * a^2 * g^7 + 50633 * a * g^8 + g^9)
  + (K : ℝ) ^7 * (a - g) ^7 * (6435 * a^8 + 2170310 * a^7 * g + 44508166 * a^6 * g^2 + 185476014 * a^5 * g^3 + 212701100 * a^4 * g^4 + 68924530 * a^3 * g^5 + 5092650 * a^2 * g^6 + 39194 * a * g^7 + g^8)
  + (K : ℝ) ^8 * (a - g) ^8 * (6435 * a^7 + 1015015 * a^6 * g + 11757759 * a^5 * g^2 + 27298275 * a^4 * g^3 + 15613705 * a^3 * g^4 + 1940085 * a^2 * g^5 + 26325 * a * g^6 + g^7)
  + (K : ℝ) ^9 * (a - g) ^9 * (5005 * a^6 + 362790 * a^5 * g + 2230071 * a^4 * g^2 + 2570836 * a^3 * g^3 + 582171 * a^2 * g^4 + 14886 * a * g^5 + g^6)
  + (K : ℝ) ^10 * (a - g) ^10 * (3003 * a^5 + 96669 * a^4 * g + 285014 * a^3 * g^2 + 132594 * a^2 * g^3 + 6879 * a * g^4 + g^5)
  + (K : ℝ) ^11 * (a - g) ^11 * (1365 * a^4 + 18264 * a^3 * g + 21538 * a^2 * g^2 + 2512 * a * g^3 + g^4)
  + (K : ℝ) ^12 * (a - g) ^12 * (455 * a^3 + 2211 * a^2 * g + 693 * a * g^2 + g^3)
  + (K : ℝ) ^13 * (a - g) ^13 * (105 * a^2 + 134 * a * g + g^2)
  + (K : ℝ) ^14 * (a - g) ^14 * (15 * a + g)
  + (K : ℝ) ^15 * (a - g) ^15

set_option maxHeartbeats 1600000000 in
/-- Recursion satisfied by the sixteenth-moment correction polynomial `Q`. -/
theorem waitWeightSixteenthQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightSixteenthQ a g (K + 1) =
      g * waitWeightSixteenthP a g +
        a * ((K : ℝ) + 1) * waitWeightSixteenthQ a g K -
          (a - g) ^ 16 * ((K : ℝ) + 1) ^ 16 := by
  simp only [waitWeightSixteenthQ, waitWeightSixteenthP]
  push_cast
  ring

set_option maxHeartbeats 800000000 in
/-- The exact sixteenth-moment identity for wait weights. No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_sixteenthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 16 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 16 * g ^ t * a ^ (K - t)) =
      g * waitWeightSixteenthP a g * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightSixteenthQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightSixteenthQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 16 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 16 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 16 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 16 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 16 * g ^ (K + 1) := by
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
          (a - g) ^ 16 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 16 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 16 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 16 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightSixteenthQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightSixteenthQ a g (K + 1) =
          g ^ (K + 1) * (g * waitWeightSixteenthP a g) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightSixteenthQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 16 * ((K : ℝ) + 1) ^ 16) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightSixteenthQ a g (K + 1) =
              g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                waitWeightSixteenthQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * waitWeightSixteenthP a g +
                a * ((K : ℝ) + 1) * waitWeightSixteenthQ a g K -
                  (a - g) ^ 16 * ((K : ℝ) + 1) ^ 16) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 16000000 in
/-- On the diagonal `a = g`, the sixteenth moment is the classical sum of
sixteenth powers times `a ^ K`. -/
theorem waitWeight_sixteenthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 16 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (15 * (K : ℝ) ^ 14 + 105 * (K : ℝ) ^ 13 + 175 * (K : ℝ) ^ 12 -
            315 * (K : ℝ) ^ 11 - 805 * (K : ℝ) ^ 10 + 1365 * (K : ℝ) ^ 9 +
            2775 * (K : ℝ) ^ 8 - 4845 * (K : ℝ) ^ 7 - 6275 * (K : ℝ) ^ 6 +
            11835 * (K : ℝ) ^ 5 + 7485 * (K : ℝ) ^ 4 -
            17145 * (K : ℝ) ^ 3 - 1519 * (K : ℝ) ^ 2 +
            10851 * (K : ℝ) - 3617) / 510) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 16) =
        (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (15 * (K : ℝ) ^ 14 + 105 * (K : ℝ) ^ 13 + 175 * (K : ℝ) ^ 12 -
            315 * (K : ℝ) ^ 11 - 805 * (K : ℝ) ^ 10 + 1365 * (K : ℝ) ^ 9 +
            2775 * (K : ℝ) ^ 8 - 4845 * (K : ℝ) ^ 7 - 6275 * (K : ℝ) ^ 6 +
            11835 * (K : ℝ) ^ 5 + 7485 * (K : ℝ) ^ 4 -
            17145 * (K : ℝ) ^ 3 - 1519 * (K : ℝ) ^ 2 +
            10851 * (K : ℝ) - 3617) / 510 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 16 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 16 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Seventh index-weighted binomial generating identities -/

set_option maxHeartbeats 16000000 in
theorem binomial_seventh_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 7 + 1),
      (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 *
        (A * x) ^ k * B ^ (K + 7 - k)) =
      ((K : ℝ) + 7) *
        ((A * x) * (B + A * x) ^ (K + 6) +
          63 * ((K : ℝ) + 6) * (A * x) ^ 2 * (B + A * x) ^ (K + 5) +
          301 * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 3 *
            (B + A * x) ^ (K + 4) +
          350 * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) *
            (A * x) ^ 4 * (B + A * x) ^ (K + 3) +
          140 * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) *
            ((K : ℝ) + 3) * (A * x) ^ 5 * (B + A * x) ^ (K + 2) +
          21 * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) *
            ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 6 *
            (B + A * x) ^ (K + 1) +
          ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) *
            ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
            (A * x) ^ 7 * (B + A * x) ^ K) := by
  have h1 := binomial_falling_pow_sum A B x (K + 7) 1 (by omega)
  have h2 := binomial_falling_pow_sum A B x (K + 7) 2 (by omega)
  have h3 := binomial_falling_pow_sum A B x (K + 7) 3 (by omega)
  have h4 := binomial_falling_pow_sum A B x (K + 7) 4 (by omega)
  have h5 := binomial_falling_pow_sum A B x (K + 7) 5 (by omega)
  have h6 := binomial_falling_pow_sum A B x (K + 7) 6 (by omega)
  have h7 := binomial_falling_pow_sum A B x (K + 7) 7 (by omega)
  have e1 : K + 7 - 1 = K + 6 := by omega
  have e2 : K + 7 - 2 = K + 5 := by omega
  have e3 : K + 7 - 3 = K + 4 := by omega
  have e4 : K + 7 - 4 = K + 3 := by omega
  have e5 : K + 7 - 5 = K + 2 := by omega
  have e6 : K + 7 - 6 = K + 1 := by omega
  have e7 : K + 7 - 7 = K := by omega
  calc
    (∑ k ∈ Finset.range (K + 7 + 1),
        (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 *
          (A * x) ^ k * B ^ (K + 7 - k)) =
        (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * binomialFalling (k : ℝ) 7 *
            (A * x) ^ k * B ^ (K + 7 - k)) +
        21 * (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * binomialFalling (k : ℝ) 6 *
            (A * x) ^ k * B ^ (K + 7 - k)) +
        140 * (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * binomialFalling (k : ℝ) 5 *
            (A * x) ^ k * B ^ (K + 7 - k)) +
        350 * (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * binomialFalling (k : ℝ) 4 *
            (A * x) ^ k * B ^ (K + 7 - k)) +
        301 * (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * binomialFalling (k : ℝ) 3 *
            (A * x) ^ k * B ^ (K + 7 - k)) +
        63 * (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * binomialFalling (k : ℝ) 2 *
            (A * x) ^ k * B ^ (K + 7 - k)) +
        (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * binomialFalling (k : ℝ) 1 *
            (A * x) ^ k * B ^ (K + 7 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [binomialFalling]
      ring
    _ = binomialFalling ((K + 7 : ℕ) : ℝ) 7 * (A * x) ^ 7 *
          (B + A * x) ^ (K + 7 - 7) +
        21 * (binomialFalling ((K + 7 : ℕ) : ℝ) 6 * (A * x) ^ 6 *
          (B + A * x) ^ (K + 7 - 6)) +
        140 * (binomialFalling ((K + 7 : ℕ) : ℝ) 5 * (A * x) ^ 5 *
          (B + A * x) ^ (K + 7 - 5)) +
        350 * (binomialFalling ((K + 7 : ℕ) : ℝ) 4 * (A * x) ^ 4 *
          (B + A * x) ^ (K + 7 - 4)) +
        301 * (binomialFalling ((K + 7 : ℕ) : ℝ) 3 * (A * x) ^ 3 *
          (B + A * x) ^ (K + 7 - 3)) +
        63 * (binomialFalling ((K + 7 : ℕ) : ℝ) 2 * (A * x) ^ 2 *
          (B + A * x) ^ (K + 7 - 2)) +
        (binomialFalling ((K + 7 : ℕ) : ℝ) 1 * (A * x) ^ 1 *
          (B + A * x) ^ (K + 7 - 1)) := by
      rw [h7, h6, h5, h4, h3, h2, h1]
    _ = _ := by
      simp only [binomialFalling]
      rw [e1, e2, e3, e4, e5, e6, e7]
      push_cast
      ring

/-- Explicit closed form for the seventh index-weighted geometric binomial sum,
including the extra shifted power on both rates. -/
noncomputable def waitWeightSeventhBinomialClosedForm (A B x : ℝ) (K : ℕ) : ℝ :=
  A * B * (((K : ℝ) + 7) *
    ((A * x) * (B + A * x) ^ (K + 6) +
      63 * ((K : ℝ) + 6) * (A * x) ^ 2 * (B + A * x) ^ (K + 5) +
      301 * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 3 *
        (B + A * x) ^ (K + 4) +
      350 * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) *
        (A * x) ^ 4 * (B + A * x) ^ (K + 3) +
      140 * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) *
        ((K : ℝ) + 3) * (A * x) ^ 5 * (B + A * x) ^ (K + 2) +
      21 * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) *
        ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 6 *
        (B + A * x) ^ (K + 1) +
      ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) *
        ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) *
        (A * x) ^ 7 * (B + A * x) ^ K))

/-- Seventh index-weighted binomial sum with an extra shifted power on both rates. -/
theorem binomial_seventh_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 7 + 1),
      (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
        A ^ (k + 1) * B ^ (K + 7 - k + 1)) =
      waitWeightSeventhBinomialClosedForm A B x K := by
  have hfac : ∀ k ∈ Finset.range (K + 7 + 1),
      (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
          A ^ (k + 1) * B ^ (K + 7 - k + 1) =
        A * B * ((Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 *
          (A * x) ^ k * B ^ (K + 7 - k)) := by
    intro k hk
    have hk' : k ≤ K + 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 7 - k + 1 = (K + 7 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 7 - k), mul_pow A x k]
    ring
  calc
    (∑ k ∈ Finset.range (K + 7 + 1),
        (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
          A ^ (k + 1) * B ^ (K + 7 - k + 1)) =
        ∑ k ∈ Finset.range (K + 7 + 1),
          A * B * ((Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 *
            (A * x) ^ k * B ^ (K + 7 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 7 + 1),
          ((Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 *
            (A * x) ^ k * B ^ (K + 7 - k)) := by
      rw [Finset.mul_sum]
    _ = waitWeightSeventhBinomialClosedForm A B x K := by
      rw [waitWeightSeventhBinomialClosedForm, binomial_seventh_pow_sum]

/-- All-order seventh index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_septic_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
            waitWeight a g k) =
      waitWeightSeventhBinomialClosedForm a 1 x K -
        waitWeightSeventhBinomialClosedForm g 1 x K := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 7 + 1),
            (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 7 + 1),
      (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_seventh_mul_pow_sum a 1 x K
  have hg := binomial_seventh_mul_pow_sum g 1 x K
  simp only [one_pow, mul_one] at ha hg
  rw [ha, hg]

/-- Value of the seventh index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_septic_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 *
            waitWeight a g k) =
      waitWeightSeventhBinomialClosedForm a 1 1 K -
        waitWeightSeventhBinomialClosedForm g 1 1 K := by
  have h := waitWeight_binomial_septic_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order seventh index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_septic_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 7 - k)) =
      waitWeightSeventhBinomialClosedForm a b x K -
        waitWeightSeventhBinomialClosedForm a h x K -
        waitWeightSeventhBinomialClosedForm g b x K +
        waitWeightSeventhBinomialClosedForm g h x K := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 7 + 1),
            (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 7 - k)) =
        ∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 7 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 7 + 1),
      (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 7 - k)) =
        (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
            a ^ (k + 1) * b ^ (K + 7 - k + 1) -
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
            a ^ (k + 1) * h ^ (K + 7 - k + 1) -
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
            g ^ (k + 1) * b ^ (K + 7 - k + 1) +
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 * x ^ k *
            g ^ (k + 1) * h ^ (K + 7 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 7 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_seventh_mul_pow_sum a b x K,
    binomial_seventh_mul_pow_sum a h x K,
    binomial_seventh_mul_pow_sum g b x K,
    binomial_seventh_mul_pow_sum g h x K]

/-- Value of the seventh index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_septic_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 7 + 1),
          (Nat.choose (K + 7) k : ℝ) * (k : ℝ) ^ 7 *
            waitWeight a g k * waitWeight b h (K + 7 - k)) =
      waitWeightSeventhBinomialClosedForm a b 1 K -
        waitWeightSeventhBinomialClosedForm a h 1 K -
        waitWeightSeventhBinomialClosedForm g b 1 K +
        waitWeightSeventhBinomialClosedForm g h 1 K := by
  have h := waitWeight_binomial_cross_septic_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightSixteenthMomentAndSeventhBinomialIndexMoments
