import Trial.Power.Axioms.WaitWeightSixteenthMomentAndSeventhBinomialIndexMoments

/-!
# Seventeenth wait-weight moment and eighth index-weighted binomial moments

This file proves the exact division-free seventeenth wait-weight moment, its
correction-polynomial recursion and diagonal Faulhaber form. It also proves
all-order eighth index-weighted binomial generating identities for a single
wait-weight sequence and for cross-convolutions, with `x = 1` specialisations.

The binomial development reuses the general falling-factorial summation lemma
and expands the eighth power with Stirling coefficients
`1, 127, 966, 1701, 1050, 266, 28, 1`. All identities hold for arbitrary
real rates and every horizon.
-/

namespace SafeAgents.TwoRates.WaitWeightSeventeenthMomentAndEighthBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments

/-! ## Seventeenth moment -/

/-- The Eulerian polynomial in the seventeenth-moment identity. -/
noncomputable def waitWeightSeventeenthP (a g : ℝ) : ℝ :=
a^16 + 131054 * a^15 * g + 126781020 * a^14 * g^2 + 14875399450 * a^13 * g^3 + 473353301060 * a^12 * g^4 + 5717291972382 * a^11 * g^5 + 31055652948388 * a^10 * g^6 + 83137223185370 * a^9 * g^7 + 114890380658550 * a^8 * g^8 + 83137223185370 * a^7 * g^9 + 31055652948388 * a^6 * g^10 + 5717291972382 * a^5 * g^11 + 473353301060 * a^4 * g^12 + 14875399450 * a^3 * g^13 + 126781020 * a^2 * g^14 + 131054 * a * g^15 + g^16

set_option maxHeartbeats 3200000000 in
/-- The polynomial `Q` in the seventeenth-moment identity. -/
noncomputable def waitWeightSeventeenthQ (a g : ℝ) (K : ℕ) : ℝ :=
  waitWeightSeventeenthP a g
  + (K : ℝ) ^ 1 * (a - g) ^ 1 * (16 * a^15 + 982785 * a^14 * g + 587058430 * a^13 * g^2 + 46437108315 * a^12 * g^3 + 1024598862588 * a^11 * g^4 + 8603270701289 * a^10 * g^5 + 32074831781570 * a^9 * g^6 + 57445190329275 * a^8 * g^7 + 51062391403800 * a^7 * g^8 + 22452382247099 * a^6 * g^9 + 4692693109794 * a^5 * g^10 + 426916192745 * a^4 * g^11 + 14288341020 * a^3 * g^12 + 125798235 * a^2 * g^13 + 131038 * a * g^14 + g^15)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (120 * a^14 + 3471607 * a^13 * g + 1296577681 * a^12 * g^2 + 70199833398 * a^11 * g^3 + 1091208185666 * a^10 * g^4 + 6465609338585 * a^9 * g^5 + 16739490940911 * a^8 * g^6 + 20159579787828 * a^7 * g^7 + 11445901767924 * a^6 * g^8 + 2971191375033 * a^5 * g^9 + 324105480095 * a^4 * g^10 + 12529651382 * a^3 * g^11 + 121474866 * a^2 * g^12 + 130903 * a * g^13 + g^14)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (560 * a^13 + 7659873 * a^12 * g + 1796455712 * a^11 * g^2 + 66515956794 * a^10 * g^3 + 724092450128 * a^9 * g^4 + 2991901858383 * a^8 * g^5 + 5272810660032 * a^7 * g^6 + 4133630614764 * a^6 * g^7 + 1421147593680 * a^5 * g^8 + 198740897647 * a^4 * g^9 + 9554752032 * a^3 * g^10 + 110474170 * a^2 * g^11 + 130224 * a * g^12 + g^13)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (1820 * a^12 + 11805587 * a^11 * g + 1737097755 * a^10 * g^2 + 43590751961 * a^9 * g^3 + 326908355133 * a^8 * g^4 + 918385685790 * a^7 * g^5 + 1060484395278 * a^6 * g^6 + 510232969554 * a^5 * g^7 + 96495429174 * a^4 * g^8 + 6124142527 * a^3 * g^9 + 91138375 * a^2 * g^10 + 127845 * a * g^11 + g^12)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (4368 * a^11 + 13464385 * a^10 * g + 1235907578 * a^9 * g^2 + 20686550397 * a^8 * g^3 + 104156912376 * a^7 * g^4 + 191397252354 * a^6 * g^5 + 136538882844 * a^5 * g^6 + 36684630402 * a^4 * g^7 + 3230596008 * a^3 * g^8 + 65994429 * a^2 * g^9 + 121658 * a * g^10 + g^11)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (8008 * a^10 + 11741159 * a^9 * g + 664869093 * a^8 * g^2 + 7248686184 * a^7 * g^3 + 23610672672 * a^6 * g^4 + 26816713566 * a^5 * g^5 + 10796729586 * a^4 * g^6 + 1382466672 * a^3 * g^7 + 40906176 * a^2 * g^8 + 109283 * a * g^9 + g^10)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (11440 * a^9 + 7971105 * a^8 * g + 273494332 * a^7 * g^2 + 1877382164 * a^6 * g^3 + 3750474084 * a^5 * g^4 + 2417525110 * a^4 * g^5 + 473369540 * a^3 * g^6 + 21295188 * a^2 * g^7 + 89836 * a * g^8 + g^9)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (12870 * a^8 + 4245385 * a^7 * g + 85871533 * a^6 * g^2 + 353457909 * a^5 * g^3 + 399962725 * a^4 * g^4 + 127406155 * a^3 * g^5 + 9157095 * a^2 * g^6 + 65527 * a * g^7 + g^8)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (11440 * a^7 + 1770625 * a^6 * g + 20261922 * a^5 * g^2 + 46501903 * a^4 * g^3 + 26237068 * a^3 * g^4 + 3193743 * a^2 * g^5 + 41218 * a * g^6 + g^7)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (8008 * a^6 + 571143 * a^5 * g + 3471789 * a^4 * g^2 + 3956254 * a^3 * g^3 + 881754 * a^2 * g^4 + 21771 * a * g^5 + g^6)
  + (K : ℝ) ^ 11 * (a - g) ^ 11 * (4368 * a^5 + 138657 * a^4 * g + 404420 * a^3 * g^2 + 185718 * a^2 * g^3 + 9396 * a * g^4 + g^5)
  + (K : ℝ) ^ 12 * (a - g) ^ 12 * (1820 * a^4 + 24051 * a^3 * g + 28039 * a^2 * g^2 + 3209 * a * g^3 + g^4)
  + (K : ℝ) ^ 13 * (a - g) ^ 13 * (560 * a^3 + 2689 * a^2 * g + 830 * a * g^2 + g^3)
  + (K : ℝ) ^ 14 * (a - g) ^ 14 * (120 * a^2 + 151 * a * g + g^2)
  + (K : ℝ) ^ 15 * (a - g) ^ 15 * (16 * a + g)
  + (K : ℝ) ^ 16 * (a - g) ^ 16

set_option maxHeartbeats 3200000000 in
/-- Recursion satisfied by the seventeenth-moment correction polynomial `Q`. -/
theorem waitWeightSeventeenthQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightSeventeenthQ a g (K + 1) =
      g * waitWeightSeventeenthP a g +
        a * ((K : ℝ) + 1) * waitWeightSeventeenthQ a g K -
          (a - g) ^ 17 * ((K : ℝ) + 1) ^ 17 := by
  simp only [waitWeightSeventeenthQ, waitWeightSeventeenthP]
  push_cast
  ring

set_option maxHeartbeats 1600000000 in
/-- The exact seventeenth-moment identity for wait weights. No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_seventeenthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 17 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 17 * g ^ t * a ^ (K - t)) =
      g * waitWeightSeventeenthP a g * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightSeventeenthQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightSeventeenthQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 17 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 17 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 17 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 17 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 17 * g ^ (K + 1) := by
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
          (a - g) ^ 17 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 17 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 17 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 17 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightSeventeenthQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightSeventeenthQ a g (K + 1) =
          g ^ (K + 1) * (g * waitWeightSeventeenthP a g) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightSeventeenthQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 17 * ((K : ℝ) + 1) ^ 17) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightSeventeenthQ a g (K + 1) =
              g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                waitWeightSeventeenthQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * waitWeightSeventeenthP a g +
                a * ((K : ℝ) + 1) * waitWeightSeventeenthQ a g K -
                  (a - g) ^ 17 * ((K : ℝ) + 1) ^ 17) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 16000000 in
/-- On the diagonal `a = g`, the seventeenth moment is the classical sum of
seventeenth powers times `a ^ K`. -/
theorem waitWeight_seventeenthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 17 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * (10 * (K : ℝ) ^ 14 + 70 * (K : ℝ) ^ 13 + 105 * (K : ℝ) ^ 12 - 280 * (K : ℝ) ^ 11 - 565 * (K : ℝ) ^ 10 + 1410 * (K : ℝ) ^ 9 + 2165 * (K : ℝ) ^ 8 - 5740 * (K : ℝ) ^ 7 - 5271 * (K : ℝ) ^ 6 + 16282 * (K : ℝ) ^ 5 + 5857 * (K : ℝ) ^ 4 - 27996 * (K : ℝ) ^ 3 + 3147 * (K : ℝ) ^ 2 + 21702 * (K : ℝ) - 10851) / 180) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 17) =
        ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * (10 * (K : ℝ) ^ 14 + 70 * (K : ℝ) ^ 13 + 105 * (K : ℝ) ^ 12 - 280 * (K : ℝ) ^ 11 - 565 * (K : ℝ) ^ 10 + 1410 * (K : ℝ) ^ 9 + 2165 * (K : ℝ) ^ 8 - 5740 * (K : ℝ) ^ 7 - 5271 * (K : ℝ) ^ 6 + 16282 * (K : ℝ) ^ 5 + 5857 * (K : ℝ) ^ 4 - 27996 * (K : ℝ) ^ 3 + 3147 * (K : ℝ) ^ 2 + 21702 * (K : ℝ) - 10851) / 180) := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 17 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 17 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Eighth index-weighted binomial generating identities -/

set_option maxHeartbeats 64000000 in
theorem binomial_eighth_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 8 + 1),
      (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 *
        (A * x) ^ k * B ^ (K + 8 - k)) =
      ((K : ℝ) + 8) * ((A * x) ^ 1 * (B + A * x) ^ (K + 7) + 127 * ((K : ℝ) + 7) * (A * x) ^ 2 * (B + A * x) ^ (K + 6) + 966 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 3 * (B + A * x) ^ (K + 5) + 1701 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 4 * (B + A * x) ^ (K + 4) + 1050 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 5 * (B + A * x) ^ (K + 3) + 266 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 6 * (B + A * x) ^ (K + 2) + 28 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 7 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 8 * (B + A * x) ^ K) := by
  have h1 := binomial_falling_pow_sum A B x (K + 8) 1 (by omega)
  have h2 := binomial_falling_pow_sum A B x (K + 8) 2 (by omega)
  have h3 := binomial_falling_pow_sum A B x (K + 8) 3 (by omega)
  have h4 := binomial_falling_pow_sum A B x (K + 8) 4 (by omega)
  have h5 := binomial_falling_pow_sum A B x (K + 8) 5 (by omega)
  have h6 := binomial_falling_pow_sum A B x (K + 8) 6 (by omega)
  have h7 := binomial_falling_pow_sum A B x (K + 8) 7 (by omega)
  have h8 := binomial_falling_pow_sum A B x (K + 8) 8 (by omega)
  have e1 : K + 8 - 1 = K + 7 := by omega
  have e2 : K + 8 - 2 = K + 6 := by omega
  have e3 : K + 8 - 3 = K + 5 := by omega
  have e4 : K + 8 - 4 = K + 4 := by omega
  have e5 : K + 8 - 5 = K + 3 := by omega
  have e6 : K + 8 - 6 = K + 2 := by omega
  have e7 : K + 8 - 7 = K + 1 := by omega
  have e8 : K + 8 - 8 = K := by omega
  calc
    (∑ k ∈ Finset.range (K + 8 + 1),
        (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 *
          (A * x) ^ k * B ^ (K + 8 - k)) =
        (∑ k ∈ Finset.range (K + 8 + 1), (Nat.choose (K + 8) k : ℝ) * binomialFalling (k : ℝ) 8 * (A * x) ^ k * B ^ (K + 8 - k)) + 28 * (∑ k ∈ Finset.range (K + 8 + 1), (Nat.choose (K + 8) k : ℝ) * binomialFalling (k : ℝ) 7 * (A * x) ^ k * B ^ (K + 8 - k)) + 266 * (∑ k ∈ Finset.range (K + 8 + 1), (Nat.choose (K + 8) k : ℝ) * binomialFalling (k : ℝ) 6 * (A * x) ^ k * B ^ (K + 8 - k)) + 1050 * (∑ k ∈ Finset.range (K + 8 + 1), (Nat.choose (K + 8) k : ℝ) * binomialFalling (k : ℝ) 5 * (A * x) ^ k * B ^ (K + 8 - k)) + 1701 * (∑ k ∈ Finset.range (K + 8 + 1), (Nat.choose (K + 8) k : ℝ) * binomialFalling (k : ℝ) 4 * (A * x) ^ k * B ^ (K + 8 - k)) + 966 * (∑ k ∈ Finset.range (K + 8 + 1), (Nat.choose (K + 8) k : ℝ) * binomialFalling (k : ℝ) 3 * (A * x) ^ k * B ^ (K + 8 - k)) + 127 * (∑ k ∈ Finset.range (K + 8 + 1), (Nat.choose (K + 8) k : ℝ) * binomialFalling (k : ℝ) 2 * (A * x) ^ k * B ^ (K + 8 - k)) + (∑ k ∈ Finset.range (K + 8 + 1), (Nat.choose (K + 8) k : ℝ) * binomialFalling (k : ℝ) 1 * (A * x) ^ k * B ^ (K + 8 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [binomialFalling]
      ring
    _ = binomialFalling ((K + 8 : ℕ) : ℝ) 8 * (A * x) ^ 8 * (B + A * x) ^ (K + 8 - 8) + 28 * (binomialFalling ((K + 8 : ℕ) : ℝ) 7 * (A * x) ^ 7 * (B + A * x) ^ (K + 8 - 7)) + 266 * (binomialFalling ((K + 8 : ℕ) : ℝ) 6 * (A * x) ^ 6 * (B + A * x) ^ (K + 8 - 6)) + 1050 * (binomialFalling ((K + 8 : ℕ) : ℝ) 5 * (A * x) ^ 5 * (B + A * x) ^ (K + 8 - 5)) + 1701 * (binomialFalling ((K + 8 : ℕ) : ℝ) 4 * (A * x) ^ 4 * (B + A * x) ^ (K + 8 - 4)) + 966 * (binomialFalling ((K + 8 : ℕ) : ℝ) 3 * (A * x) ^ 3 * (B + A * x) ^ (K + 8 - 3)) + 127 * (binomialFalling ((K + 8 : ℕ) : ℝ) 2 * (A * x) ^ 2 * (B + A * x) ^ (K + 8 - 2)) + binomialFalling ((K + 8 : ℕ) : ℝ) 1 * (A * x) ^ 1 * (B + A * x) ^ (K + 8 - 1) := by
      rw [h8, h7, h6, h5, h4, h3, h2, h1]
    _ = _ := by
      simp only [binomialFalling]
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
      push_cast
      ring

/-- Explicit closed form for the eighth index-weighted geometric binomial sum,
including the extra shifted power on both rates. -/
noncomputable def waitWeightEighthBinomialClosedForm (A B x : ℝ) (K : ℕ) : ℝ :=
  A * B * (((K : ℝ) + 8) * ((A * x) ^ 1 * (B + A * x) ^ (K + 7) + 127 * ((K : ℝ) + 7) * (A * x) ^ 2 * (B + A * x) ^ (K + 6) + 966 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 3 * (B + A * x) ^ (K + 5) + 1701 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 4 * (B + A * x) ^ (K + 4) + 1050 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 5 * (B + A * x) ^ (K + 3) + 266 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 6 * (B + A * x) ^ (K + 2) + 28 * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 7 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 8 * (B + A * x) ^ K))

/-- Eighth index-weighted binomial sum with an extra shifted power on both rates. -/
theorem binomial_eighth_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 8 + 1),
      (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
        A ^ (k + 1) * B ^ (K + 8 - k + 1)) =
      waitWeightEighthBinomialClosedForm A B x K := by
  have hfac : ∀ k ∈ Finset.range (K + 8 + 1),
      (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
          A ^ (k + 1) * B ^ (K + 8 - k + 1) =
        A * B * ((Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 *
          (A * x) ^ k * B ^ (K + 8 - k)) := by
    intro k hk
    have hk' : k ≤ K + 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 8 - k + 1 = (K + 8 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 8 - k), mul_pow A x k]
    ring
  calc
    (∑ k ∈ Finset.range (K + 8 + 1),
        (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
          A ^ (k + 1) * B ^ (K + 8 - k + 1)) =
        ∑ k ∈ Finset.range (K + 8 + 1),
          A * B * ((Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 *
            (A * x) ^ k * B ^ (K + 8 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 8 + 1),
          ((Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 *
            (A * x) ^ k * B ^ (K + 8 - k)) := by
      rw [Finset.mul_sum]
    _ = waitWeightEighthBinomialClosedForm A B x K := by
      rw [waitWeightEighthBinomialClosedForm, binomial_eighth_pow_sum]

/-- All-order eighth index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_octic_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 8 + 1),
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
            waitWeight a g k) =
      waitWeightEighthBinomialClosedForm a 1 x K -
        waitWeightEighthBinomialClosedForm g 1 x K := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 8 + 1),
            (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 8 + 1),
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 8 + 1),
      (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_eighth_mul_pow_sum a 1 x K
  have hg := binomial_eighth_mul_pow_sum g 1 x K
  simp only [one_pow, mul_one] at ha hg
  rw [ha, hg]

/-- Value of the eighth index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_octic_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 8 + 1),
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 *
            waitWeight a g k) =
      waitWeightEighthBinomialClosedForm a 1 1 K -
        waitWeightEighthBinomialClosedForm g 1 1 K := by
  have h := waitWeight_binomial_octic_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order eighth index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_octic_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 8 + 1),
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 8 - k)) =
      waitWeightEighthBinomialClosedForm a b x K -
        waitWeightEighthBinomialClosedForm a h x K -
        waitWeightEighthBinomialClosedForm g b x K +
        waitWeightEighthBinomialClosedForm g h x K := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 8 + 1),
            (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 8 - k)) =
        ∑ k ∈ Finset.range (K + 8 + 1),
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 8 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 8 + 1),
      (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 8 - k)) =
        (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
            a ^ (k + 1) * b ^ (K + 8 - k + 1) -
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
            a ^ (k + 1) * h ^ (K + 8 - k + 1) -
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
            g ^ (k + 1) * b ^ (K + 8 - k + 1) +
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 * x ^ k *
            g ^ (k + 1) * h ^ (K + 8 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 8 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_eighth_mul_pow_sum a b x K,
    binomial_eighth_mul_pow_sum a h x K,
    binomial_eighth_mul_pow_sum g b x K,
    binomial_eighth_mul_pow_sum g h x K]

/-- Value of the eighth index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_octic_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 8 + 1),
          (Nat.choose (K + 8) k : ℝ) * (k : ℝ) ^ 8 *
            waitWeight a g k * waitWeight b h (K + 8 - k)) =
      waitWeightEighthBinomialClosedForm a b 1 K -
        waitWeightEighthBinomialClosedForm a h 1 K -
        waitWeightEighthBinomialClosedForm g b 1 K +
        waitWeightEighthBinomialClosedForm g h 1 K := by
  have h := waitWeight_binomial_cross_octic_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightSeventeenthMomentAndEighthBinomialIndexMoments
