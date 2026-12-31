import Trial.Power.Axioms.WaitWeightSeventeenthMomentAndEighthBinomialIndexMoments

/-!
# Eighteenth wait-weight moment and ninth index-weighted binomial moments

This file proves the exact division-free eighteenth wait-weight moment, its
correction-polynomial recursion and diagonal Faulhaber form. It also proves
all-order ninth index-weighted binomial generating identities for a single
wait-weight sequence and for cross-convolutions, with `x = 1` specialisations.

The binomial development reuses the general falling-factorial summation lemma
and expands the ninth power with Stirling coefficients
`1, 255, 3025, 7770, 6951, 2646, 462, 36, 1`. All identities hold for arbitrary
real rates and every horizon.
-/

namespace SafeAgents.TwoRates.WaitWeightEighteenthMomentAndNinthBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments

set_option maxRecDepth 10000

/-! ## Eighteenth moment -/

/-- The Eulerian polynomial in the eighteenth-moment identity. -/
noncomputable def waitWeightEighteenthP (a g : ℝ) : ℝ :=
a^17 + 262125 * a^16 * g + 382439924 * a^15 * g^2 + 61403313100 * a^14 * g^3 + 2575022097600 * a^13 * g^4 + 40457344748072 * a^12 * g^5 + 285997074307300 * a^11 * g^6 + 1006709967915228 * a^10 * g^7 + 1865385657780650 * a^9 * g^8 + 1865385657780650 * a^8 * g^9 + 1006709967915228 * a^7 * g^10 + 285997074307300 * a^6 * g^11 + 40457344748072 * a^5 * g^12 + 2575022097600 * a^4 * g^13 + 61403313100 * a^3 * g^14 + 382439924 * a^2 * g^15 + 262125 * a * g^16 + g^17

set_option maxHeartbeats 6400000000 in
/-- The polynomial `Q` in the eighteenth-moment identity. -/
noncomputable def waitWeightEighteenthQ (a g : ℝ) (K : ℕ) : ℝ :=
  waitWeightEighteenthP a g
  + (K : ℝ) ^ 1 * (a - g) ^ 1 * (17 * a^16 + 2096864 * a^15 * g + 1901715300 * a^14 * g^2 + 208255592300 * a^13 * g^3 + 6153592913780 * a^12 * g^4 + 68607503668584 * a^11 * g^5 + 341612182432268 * a^10 * g^6 + 831372231853700 * a^9 * g^7 + 1034013425926950 * a^8 * g^8 + 665097785482960 * a^7 * g^9 + 217389570638716 * a^6 * g^10 + 34303751834292 * a^5 * g^11 + 2366766505300 * a^4 * g^12 + 59501597800 * a^3 * g^13 + 380343060 * a^2 * g^14 + 262108 * a * g^15 + g^16)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (136 * a^15 + 7927679 * a^14 * g + 4521922364 * a^13 * g^2 + 342795374079 * a^12 * g^3 + 7252837958296 * a^11 * g^4 + 58309008589459 * a^10 * g^5 + 207441752415212 * a^9 * g^6 + 352637756159187 * a^8 * g^7 + 295192565829912 * a^7 * g^8 + 120839706604973 * a^6 * g^9 + 23113810266004 * a^5 * g^10 + 1873693929709 * a^4 * g^11 + 53456468424 * a^3 * g^12 + 370580609 * a^2 * g^13 + 261956 * a * g^14 + g^15)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (680 * a^14 + 18798633 * a^13 * g + 6777863293 * a^12 * g^2 + 356024673406 * a^11 * g^3 + 5376830004246 * a^10 * g^4 + 30933852540035 * a^9 * g^5 + 77584380428199 * a^8 * g^6 + 90138299326164 * a^7 * g^7 + 49038013799628 * a^6 * g^8 + 12064338319903 * a^5 * g^9 + 1224171343035 * a^4 * g^10 + 42519597518 * a^3 * g^11 + 344116118 * a^2 * g^12 + 261141 * a * g^13 + g^14)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (2380 * a^13 + 31292887 * a^12 * g + 7137610434 * a^11 * g^2 + 258249942188 * a^10 * g^3 + 2750950993442 * a^9 * g^4 + 11117482814187 * a^8 * g^5 + 19124901227508 * a^7 * g^6 + 14578400742864 * a^6 * g^7 + 4840771304016 * a^5 * g^8 + 645964039613 * a^4 * g^9 + 28929701738 * a^3 * g^10 + 294285060 * a^2 * g^11 + 258082 * a * g^12 + g^13)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (6188 * a^12 + 38782405 * a^11 * g + 5579464339 * a^10 * g^2 + 137460121751 * a^9 * g^3 + 1013185320189 * a^8 * g^4 + 2795867586546 * a^7 * g^5 + 3164640089310 * a^6 * g^6 + 1486404426990 * a^5 * g^7 + 272309314854 * a^4 * g^8 + 16475874841 * a^3 * g^9 + 224465471 * a^2 * g^10 + 249515 * a * g^11 + g^12)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (12376 * a^11 + 37026783 * a^10 * g + 3336185288 * a^9 * g^2 + 55000247877 * a^8 * g^3 + 272951079024 * a^7 * g^4 + 493961569782 * a^6 * g^5 + 346199557776 * a^5 * g^6 + 90931282122 * a^4 * g^7 + 7746151608 * a^3 * g^8 + 148899611 * a^2 * g^9 + 230952 * a * g^10 + g^11)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (19448 * a^10 + 27786329 * a^9 * g + 1549120929 * a^8 * g^2 + 16672675164 * a^7 * g^3 + 53627336076 * a^6 * g^4 + 60074234646 * a^5 * g^5 + 23780416806 * a^4 * g^6 + 2972936796 * a^3 * g^7 + 84305076 * a^2 * g^8 + 199129 * a * g^9 + g^10)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (24310 * a^9 + 16564835 * a^8 * g + 560826626 * a^7 * g^2 + 3806442998 * a^6 * g^3 + 7517577254 * a^5 * g^4 + 4781812940 * a^4 * g^5 + 919687670 * a^3 * g^6 + 40133594 * a^2 * g^7 + 155372 * a * g^8 + g^9)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (24310 * a^8 + 7866715 * a^7 * g + 157281049 * a^6 * g^2 + 640775131 * a^5 * g^3 + 717155677 * a^4 * g^4 + 225279817 * a^3 * g^5 + 15833107 * a^2 * g^6 + 106753 * a * g^7 + g^8)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (19448 * a^7 + 2960959 * a^6 * g + 33533004 * a^5 * g^2 + 76214075 * a^4 * g^3 + 42514600 * a^3 * g^4 + 5087877 * a^2 * g^5 + 62996 * a * g^6 + g^7)
  + (K : ℝ) ^ 11 * (a - g) ^ 11 * (12376 * a^6 + 870297 * a^5 * g + 5239677 * a^4 * g^2 + 5912386 * a^3 * g^3 + 1300170 * a^2 * g^4 + 31173 * a * g^5 + g^6)
  + (K : ℝ) ^ 12 * (a - g) ^ 12 * (6188 * a^5 + 194039 * a^4 * g + 560690 * a^3 * g^2 + 254632 * a^2 * g^3 + 12610 * a * g^4 + g^5)
  + (K : ℝ) ^ 13 * (a - g) ^ 13 * (2380 * a^4 + 31109 * a^3 * g + 35907 * a^2 * g^2 + 4043 * a * g^3 + g^4)
  + (K : ℝ) ^ 14 * (a - g) ^ 14 * (680 * a^3 + 3231 * a^2 * g + 984 * a * g^2 + g^3)
  + (K : ℝ) ^ 15 * (a - g) ^ 15 * (136 * a^2 + 169 * a * g + g^2)
  + (K : ℝ) ^ 16 * (a - g) ^ 16 * (17 * a + g)
  + (K : ℝ) ^ 17 * (a - g) ^ 17

set_option maxHeartbeats 6400000000 in
/-- Recursion satisfied by the eighteenth-moment correction polynomial `Q`. -/
theorem waitWeightEighteenthQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightEighteenthQ a g (K + 1) =
      g * waitWeightEighteenthP a g +
        a * ((K : ℝ) + 1) * waitWeightEighteenthQ a g K -
          (a - g) ^ 18 * ((K : ℝ) + 1) ^ 18 := by
  simp only [waitWeightEighteenthQ, waitWeightEighteenthP]
  push_cast
  ring

set_option maxHeartbeats 3200000000 in
/-- The exact eighteenth-moment identity for wait weights. No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_eighteenthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 18 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 18 * g ^ t * a ^ (K - t)) =
      g * waitWeightEighteenthP a g * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightEighteenthQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightEighteenthQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 18 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 18 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 18 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 18 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 18 * g ^ (K + 1) := by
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
          (a - g) ^ 18 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 18 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 18 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 18 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightEighteenthQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightEighteenthQ a g (K + 1) =
          g ^ (K + 1) * (g * waitWeightEighteenthP a g) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightEighteenthQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 18 * ((K : ℝ) + 1) ^ 18) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightEighteenthQ a g (K + 1) =
              g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                waitWeightEighteenthQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * waitWeightEighteenthP a g +
                a * ((K : ℝ) + 1) * waitWeightEighteenthQ a g K -
                  (a - g) ^ 18 * ((K : ℝ) + 1) ^ 18) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 64000000 in
/-- On the diagonal `a = g`, the eighteenth moment is the classical sum of
eighteenth powers times `a ^ K`. -/
theorem waitWeight_eighteenthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 18 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) * (105 * (K : ℝ) ^ 16 + 840 * (K : ℝ) ^ 15 + 1680 * (K : ℝ) ^ 14 - 2940 * (K : ℝ) ^ 13 - 9996 * (K : ℝ) ^ 12 + 16464 * (K : ℝ) ^ 11 + 48132 * (K : ℝ) ^ 10 - 80430 * (K : ℝ) ^ 9 - 167958 * (K : ℝ) ^ 8 + 292152 * (K : ℝ) ^ 7 + 380576 * (K : ℝ) ^ 6 - 716940 * (K : ℝ) ^ 5 - 454036 * (K : ℝ) ^ 4 + 1039524 * (K : ℝ) ^ 3 + 92162 * (K : ℝ) ^ 2 - 658005 * (K : ℝ) + 219335) / 3990) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 18) =
        ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) * (105 * (K : ℝ) ^ 16 + 840 * (K : ℝ) ^ 15 + 1680 * (K : ℝ) ^ 14 - 2940 * (K : ℝ) ^ 13 - 9996 * (K : ℝ) ^ 12 + 16464 * (K : ℝ) ^ 11 + 48132 * (K : ℝ) ^ 10 - 80430 * (K : ℝ) ^ 9 - 167958 * (K : ℝ) ^ 8 + 292152 * (K : ℝ) ^ 7 + 380576 * (K : ℝ) ^ 6 - 716940 * (K : ℝ) ^ 5 - 454036 * (K : ℝ) ^ 4 + 1039524 * (K : ℝ) ^ 3 + 92162 * (K : ℝ) ^ 2 - 658005 * (K : ℝ) + 219335) / 3990) := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 18 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 18 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Ninth index-weighted binomial generating identities -/

set_option maxHeartbeats 320000000 in
theorem binomial_ninth_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 9 + 1),
      (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 *
        (A * x) ^ k * B ^ (K + 9 - k)) =
      ((K : ℝ) + 9) * ((A * x) ^ 1 * (B + A * x) ^ (K + 8) + 255 * ((K : ℝ) + 8) * (A * x) ^ 2 * (B + A * x) ^ (K + 7) + 3025 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * (A * x) ^ 3 * (B + A * x) ^ (K + 6) + 7770 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 4 * (B + A * x) ^ (K + 5) + 6951 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 5 * (B + A * x) ^ (K + 4) + 2646 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 6 * (B + A * x) ^ (K + 3) + 462 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 7 * (B + A * x) ^ (K + 2) + 36 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 8 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 9 * (B + A * x) ^ K) := by
  have h1 := binomial_falling_pow_sum A B x (K + 9) 1 (by omega)
  have h2 := binomial_falling_pow_sum A B x (K + 9) 2 (by omega)
  have h3 := binomial_falling_pow_sum A B x (K + 9) 3 (by omega)
  have h4 := binomial_falling_pow_sum A B x (K + 9) 4 (by omega)
  have h5 := binomial_falling_pow_sum A B x (K + 9) 5 (by omega)
  have h6 := binomial_falling_pow_sum A B x (K + 9) 6 (by omega)
  have h7 := binomial_falling_pow_sum A B x (K + 9) 7 (by omega)
  have h8 := binomial_falling_pow_sum A B x (K + 9) 8 (by omega)
  have h9 := binomial_falling_pow_sum A B x (K + 9) 9 (by omega)
  have e1 : K + 9 - 1 = K + 8 := by omega
  have e2 : K + 9 - 2 = K + 7 := by omega
  have e3 : K + 9 - 3 = K + 6 := by omega
  have e4 : K + 9 - 4 = K + 5 := by omega
  have e5 : K + 9 - 5 = K + 4 := by omega
  have e6 : K + 9 - 6 = K + 3 := by omega
  have e7 : K + 9 - 7 = K + 2 := by omega
  have e8 : K + 9 - 8 = K + 1 := by omega
  have e9 : K + 9 - 9 = K := by omega
  calc
    (∑ k ∈ Finset.range (K + 9 + 1),
        (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 *
          (A * x) ^ k * B ^ (K + 9 - k)) =
        (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 9 * (A * x) ^ k * B ^ (K + 9 - k)) + 36 * (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 8 * (A * x) ^ k * B ^ (K + 9 - k)) + 462 * (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 7 * (A * x) ^ k * B ^ (K + 9 - k)) + 2646 * (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 6 * (A * x) ^ k * B ^ (K + 9 - k)) + 6951 * (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 5 * (A * x) ^ k * B ^ (K + 9 - k)) + 7770 * (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 4 * (A * x) ^ k * B ^ (K + 9 - k)) + 3025 * (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 3 * (A * x) ^ k * B ^ (K + 9 - k)) + 255 * (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 2 * (A * x) ^ k * B ^ (K + 9 - k)) + (∑ k ∈ Finset.range (K + 9 + 1), (Nat.choose (K + 9) k : ℝ) * binomialFalling (k : ℝ) 1 * (A * x) ^ k * B ^ (K + 9 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [binomialFalling]
      ring
    _ = binomialFalling ((K + 9 : ℕ) : ℝ) 9 * (A * x) ^ 9 * (B + A * x) ^ (K + 9 - 9) + 36 * (binomialFalling ((K + 9 : ℕ) : ℝ) 8 * (A * x) ^ 8 * (B + A * x) ^ (K + 9 - 8)) + 462 * (binomialFalling ((K + 9 : ℕ) : ℝ) 7 * (A * x) ^ 7 * (B + A * x) ^ (K + 9 - 7)) + 2646 * (binomialFalling ((K + 9 : ℕ) : ℝ) 6 * (A * x) ^ 6 * (B + A * x) ^ (K + 9 - 6)) + 6951 * (binomialFalling ((K + 9 : ℕ) : ℝ) 5 * (A * x) ^ 5 * (B + A * x) ^ (K + 9 - 5)) + 7770 * (binomialFalling ((K + 9 : ℕ) : ℝ) 4 * (A * x) ^ 4 * (B + A * x) ^ (K + 9 - 4)) + 3025 * (binomialFalling ((K + 9 : ℕ) : ℝ) 3 * (A * x) ^ 3 * (B + A * x) ^ (K + 9 - 3)) + 255 * (binomialFalling ((K + 9 : ℕ) : ℝ) 2 * (A * x) ^ 2 * (B + A * x) ^ (K + 9 - 2)) + binomialFalling ((K + 9 : ℕ) : ℝ) 1 * (A * x) ^ 1 * (B + A * x) ^ (K + 9 - 1) := by
      rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
    _ = _ := by
      simp only [binomialFalling]
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
      push_cast
      ring

/-- Explicit closed form for the ninth index-weighted geometric binomial sum,
including the extra shifted power on both rates. -/
noncomputable def waitWeightNinthBinomialClosedForm (A B x : ℝ) (K : ℕ) : ℝ :=
  A * B * (((K : ℝ) + 9) * ((A * x) ^ 1 * (B + A * x) ^ (K + 8) + 255 * ((K : ℝ) + 8) * (A * x) ^ 2 * (B + A * x) ^ (K + 7) + 3025 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * (A * x) ^ 3 * (B + A * x) ^ (K + 6) + 7770 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 4 * (B + A * x) ^ (K + 5) + 6951 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 5 * (B + A * x) ^ (K + 4) + 2646 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 6 * (B + A * x) ^ (K + 3) + 462 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 7 * (B + A * x) ^ (K + 2) + 36 * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 8 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 9 * (B + A * x) ^ K))

/-- Ninth index-weighted binomial sum with an extra shifted power on both rates. -/
theorem binomial_ninth_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 9 + 1),
      (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
        A ^ (k + 1) * B ^ (K + 9 - k + 1)) =
      waitWeightNinthBinomialClosedForm A B x K := by
  have hfac : ∀ k ∈ Finset.range (K + 9 + 1),
      (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
          A ^ (k + 1) * B ^ (K + 9 - k + 1) =
        A * B * ((Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 *
          (A * x) ^ k * B ^ (K + 9 - k)) := by
    intro k hk
    have hk' : k ≤ K + 9 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 9 - k + 1 = (K + 9 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 9 - k), mul_pow A x k]
    ring
  calc
    (∑ k ∈ Finset.range (K + 9 + 1),
        (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
          A ^ (k + 1) * B ^ (K + 9 - k + 1)) =
        ∑ k ∈ Finset.range (K + 9 + 1),
          A * B * ((Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 *
            (A * x) ^ k * B ^ (K + 9 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 9 + 1),
          ((Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 *
            (A * x) ^ k * B ^ (K + 9 - k)) := by
      rw [Finset.mul_sum]
    _ = waitWeightNinthBinomialClosedForm A B x K := by
      rw [waitWeightNinthBinomialClosedForm, binomial_ninth_pow_sum]

/-- All-order ninth index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_ninth_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 9 + 1),
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
            waitWeight a g k) =
      waitWeightNinthBinomialClosedForm a 1 x K -
        waitWeightNinthBinomialClosedForm g 1 x K := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 9 + 1),
            (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 9 + 1),
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 9 + 1),
      (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_ninth_mul_pow_sum a 1 x K
  have hg := binomial_ninth_mul_pow_sum g 1 x K
  simp only [one_pow, mul_one] at ha hg
  rw [ha, hg]

/-- Value of the ninth index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_ninth_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 9 + 1),
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 *
            waitWeight a g k) =
      waitWeightNinthBinomialClosedForm a 1 1 K -
        waitWeightNinthBinomialClosedForm g 1 1 K := by
  have h := waitWeight_binomial_ninth_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order ninth index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_ninth_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 9 + 1),
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 9 - k)) =
      waitWeightNinthBinomialClosedForm a b x K -
        waitWeightNinthBinomialClosedForm a h x K -
        waitWeightNinthBinomialClosedForm g b x K +
        waitWeightNinthBinomialClosedForm g h x K := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 9 + 1),
            (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 9 - k)) =
        ∑ k ∈ Finset.range (K + 9 + 1),
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 9 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 9 + 1),
      (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 9 - k)) =
        (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
            a ^ (k + 1) * b ^ (K + 9 - k + 1) -
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
            a ^ (k + 1) * h ^ (K + 9 - k + 1) -
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
            g ^ (k + 1) * b ^ (K + 9 - k + 1) +
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 * x ^ k *
            g ^ (k + 1) * h ^ (K + 9 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 9 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_ninth_mul_pow_sum a b x K,
    binomial_ninth_mul_pow_sum a h x K,
    binomial_ninth_mul_pow_sum g b x K,
    binomial_ninth_mul_pow_sum g h x K]

/-- Value of the ninth index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_ninth_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 9 + 1),
          (Nat.choose (K + 9) k : ℝ) * (k : ℝ) ^ 9 *
            waitWeight a g k * waitWeight b h (K + 9 - k)) =
      waitWeightNinthBinomialClosedForm a b 1 K -
        waitWeightNinthBinomialClosedForm a h 1 K -
        waitWeightNinthBinomialClosedForm g b 1 K +
        waitWeightNinthBinomialClosedForm g h 1 K := by
  have h := waitWeight_binomial_cross_ninth_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightEighteenthMomentAndNinthBinomialIndexMoments
