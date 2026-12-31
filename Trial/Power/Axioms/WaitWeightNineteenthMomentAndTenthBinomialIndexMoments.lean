import Trial.Power.Axioms.WaitWeightEighteenthMomentAndNinthBinomialIndexMoments

/-!
# Nineteenth wait-weight moment and tenth index-weighted binomial moments

This file proves the exact division-free nineteenth wait-weight moment, its
correction-polynomial recursion and diagonal Faulhaber form. It also proves
all-order tenth index-weighted binomial generating identities for a single
wait-weight sequence and for cross-convolutions, with `x = 1` specialisations.

The binomial development reuses the general falling-factorial summation lemma
and expands the tenth power with Stirling coefficients
`1, 511, 9330, 34105, 42525, 22827, 5880, 750, 45, 1`. All identities hold for
arbitrary real rates and every horizon.
-/

namespace SafeAgents.TwoRates.WaitWeightNineteenthMomentAndTenthBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments

set_option maxRecDepth 10000

/-! ## Nineteenth moment -/

/-- The Eulerian polynomial in the nineteenth-moment identity. -/
noncomputable def waitWeightNineteenthP (a g : ℝ) : ℝ :=
a^18 + 524268 * a^17 * g + 1151775897 * a^16 * g^2 + 251732291184 * a^15 * g^3 + 13796160184500 * a^14 * g^4 + 278794377854832 * a^13 * g^5 + 2527925001876036 * a^12 * g^6 + 11485644635009424 * a^11 * g^7 + 27862280567093358 * a^10 * g^8 + 37307713155613000 * a^9 * g^9 + 27862280567093358 * a^8 * g^10 + 11485644635009424 * a^7 * g^11 + 2527925001876036 * a^6 * g^12 + 278794377854832 * a^5 * g^13 + 13796160184500 * a^4 * g^14 + 251732291184 * a^3 * g^15 + 1151775897 * a^2 * g^16 + 524268 * a * g^17 + g^18

set_option maxHeartbeats 12800000000 in
/-- The polynomial `Q` in the nineteenth-moment identity. -/
noncomputable def waitWeightNineteenthQ (a g : ℝ) (K : ℕ) : ℝ :=
  waitWeightNineteenthP a g
  + (K : ℝ) ^ 1 * (a - g) ^ 1 * (18 * a^17 + 4456125 * a^16 * g + 6119038784 * a^15 * g^2 + 921049696500 * a^14 * g^3 + 36050309366400 * a^13 * g^4 + 525945481724936 * a^12 * g^5 + 3431964891687600 * a^11 * g^6 + 11073809647067508 * a^10 * g^7 + 18653856577806500 * a^9 * g^8 + 16788470920025850 * a^8 * g^9 + 8053679743321824 * a^7 * g^10 + 2001979520151100 * a^6 * g^11 + 242744068488432 * a^5 * g^12 + 12875110488000 * a^4 * g^13 + 245613252400 * a^3 * g^14 + 1147319772 * a^2 * g^15 + 524250 * a * g^16 + g^17)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (153 * a^16 + 17954262 * a^15 * g + 15578469898 * a^14 * g^2 + 1638222079348 * a^13 * g^3 + 46531327194208 * a^12 * g^4 + 498242772746594 * a^11 * g^5 + 2376794535233342 * a^10 * g^6 + 5519450052864104 * a^9 * g^7 + 6511848567669654 * a^8 * g^8 + 3939842812342074 * a^7 * g^9 + 1196679723194598 * a^6 * g^10 + 172357130320820 * a^5 * g^11 + 10556476313648 * a^4 * g^12 + 225059131598 * a^3 * g^13 + 1125433618 * a^2 * g^14 + 524080 * a * g^15 + g^16)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (816 * a^15 + 45534465 * a^14 * g + 25099894472 * a^13 * g^2 + 1848228427219 * a^12 * g^3 + 38053259386992 * a^11 * g^4 + 297680423872129 * a^10 * g^5 + 1028937088272920 * a^9 * g^6 + 1694419194194091 * a^8 * g^7 + 1367502785309712 * a^7 * g^8 + 535711172601771 * a^6 * g^9 + 96901386638904 * a^5 * g^10 + 7280614472065 * a^4 * g^11 + 185488770512 * a^3 * g^12 + 1062468819 * a^2 * g^13 + 523112 * a * g^14 + g^15)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (3060 * a^14 + 81415347 * a^13 * g + 28566209239 * a^12 * g^2 + 1467538156932 * a^11 * g^3 + 21714084393336 * a^10 * g^4 + 122397308366135 * a^9 * g^5 + 300398551534251 * a^8 * g^6 + 340639813861632 * a^7 * g^7 + 180075359992956 * a^6 * g^8 + 42727835236113 * a^5 * g^9 + 4126254220605 * a^4 * g^10 + 132840123452 * a^3 * g^11 + 936041304 * a^2 * g^12 + 519237 * a * g^13 + g^14)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (8568 * a^13 + 108931953 * a^12 * g + 24302609906 * a^11 * g^2 + 863885072582 * a^10 * g^3 + 9054018690146 * a^9 * g^4 + 35998170894975 * a^8 * g^5 + 60848454958500 * a^7 * g^6 + 45457476694644 * a^6 * g^7 + 14723577272652 * a^5 * g^8 + 1899960047439 * a^4 * g^9 + 80826446442 * a^3 * g^10 + 746210182 * a^2 * g^11 + 507610 * a * g^12 + g^13)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (18564 * a^12 + 112972107 * a^11 * g + 15958288033 * a^10 * g^2 + 387486780851 * a^9 * g^3 + 2817942698325 * a^8 * g^4 + 7670294558406 * a^7 * g^5 + 8551806412434 * a^6 * g^6 + 3944852472846 * a^5 * g^7 + 705749807814 * a^4 * g^8 + 41203325775 * a^3 * g^9 + 524805165 * a^2 * g^10 + 480479 * a * g^11 + g^12)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (31824 * a^11 + 92793921 * a^10 * g + 8233625036 * a^9 * g^2 + 134083915965 * a^8 * g^3 + 657796485552 * a^7 * g^4 + 1176170994114 * a^6 * g^5 + 813033648648 * a^5 * g^6 + 209836443714 * a^4 * g^7 + 17423707680 * a^3 * g^8 + 319501053 * a^2 * g^9 + 430092 * a * g^10 + g^11)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (43758 * a^10 + 61134789 * a^9 * g + 3364119487 * a^8 * g^2 + 35824233538 * a^7 * g^3 + 114053880334 * a^6 * g^4 + 126352998556 * a^5 * g^5 + 49345482256 * a^4 * g^6 + 6053068558 * a^3 * g^7 + 165970612 * a^2 * g^8 + 354511 * a * g^9 + g^10)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (48620 * a^9 + 32492745 * a^8 * g + 1087736778 * a^7 * g^2 + 7313229816 * a^6 * g^3 + 14307231294 * a^5 * g^4 + 9002114550 * a^4 * g^5 + 1706358870 * a^3 * g^6 + 72653832 * a^2 * g^7 + 262134 * a * g^8 + g^9)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (43758 * a^8 + 13924769 * a^7 * g + 275645815 * a^6 * g^2 + 1113296451 * a^5 * g^3 + 1234584977 * a^4 * g^4 + 383350879 * a^3 * g^5 + 26449833 * a^2 * g^6 + 169757 * a * g^7 + g^8)
  + (K : ℝ) ^ 11 * (a - g) ^ 11 * (31824 * a^7 + 4775809 * a^6 * g + 53603520 * a^5 * g^2 + 120822327 * a^4 * g^3 + 66752608 * a^3 * g^4 + 7875255 * a^2 * g^5 + 94176 * a * g^6 + g^7)
  + (K : ℝ) ^ 12 * (a - g) ^ 12 * (18564 * a^6 + 1289315 * a^5 * g + 7697903 * a^4 * g^2 + 8612984 * a^3 * g^3 + 1872484 * a^2 * g^4 + 43789 * a * g^5 + g^6)
  + (K : ℝ) ^ 13 * (a - g) ^ 13 * (8568 * a^5 + 265777 * a^4 * g + 761738 * a^3 * g^2 + 342618 * a^2 * g^3 + 16658 * a * g^4 + g^5)
  + (K : ℝ) ^ 14 * (a - g) ^ 14 * (3060 * a^4 + 39611 * a^3 * g + 45321 * a^2 * g^2 + 5031 * a * g^3 + g^4)
  + (K : ℝ) ^ 15 * (a - g) ^ 15 * (816 * a^3 + 3841 * a^2 * g + 1156 * a * g^2 + g^3)
  + (K : ℝ) ^ 16 * (a - g) ^ 16 * (153 * a^2 + 188 * a * g + g^2)
  + (K : ℝ) ^ 17 * (a - g) ^ 17 * (18 * a + g)
  + (K : ℝ) ^ 18 * (a - g) ^ 18

set_option maxHeartbeats 12800000000 in
/-- Recursion satisfied by the nineteenth-moment correction polynomial `Q`. -/
theorem waitWeightNineteenthQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightNineteenthQ a g (K + 1) =
      g * waitWeightNineteenthP a g +
        a * ((K : ℝ) + 1) * waitWeightNineteenthQ a g K -
          (a - g) ^ 19 * ((K : ℝ) + 1) ^ 19 := by
  simp only [waitWeightNineteenthQ, waitWeightNineteenthP]
  push_cast
  ring

set_option maxHeartbeats 6400000000 in
/-- The exact nineteenth-moment identity for wait weights. No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_nineteenthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 19 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 19 * g ^ t * a ^ (K - t)) =
      g * waitWeightNineteenthP a g * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightNineteenthQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightNineteenthQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 19 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 19 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 19 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 19 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 19 * g ^ (K + 1) := by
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
          (a - g) ^ 19 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 19 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 19 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 19 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightNineteenthQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightNineteenthQ a g (K + 1) =
          g ^ (K + 1) * (g * waitWeightNineteenthP a g) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightNineteenthQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 19 * ((K : ℝ) + 1) ^ 19) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightNineteenthQ a g (K + 1) =
              g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                waitWeightNineteenthQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * waitWeightNineteenthP a g +
                a * ((K : ℝ) + 1) * waitWeightNineteenthQ a g K -
                  (a - g) ^ 19 * ((K : ℝ) + 1) ^ 19) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 128000000 in
/-- On the diagonal `a = g`, the nineteenth moment is the classical sum of
nineteenth powers times `a ^ K`. -/
theorem waitWeight_nineteenthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 19 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * (42 * (K : ℝ) ^ 16 + 336 * (K : ℝ) ^ 15 + 616 * (K : ℝ) ^ 14 - 1568 * (K : ℝ) ^ 13 - 4263 * (K : ℝ) ^ 12 + 10094 * (K : ℝ) ^ 11 + 22835 * (K : ℝ) ^ 10 - 55764 * (K : ℝ) ^ 9 - 87665 * (K : ℝ) ^ 8 + 231094 * (K : ℝ) ^ 7 + 213337 * (K : ℝ) ^ 6 - 657768 * (K : ℝ) ^ 5 - 236959 * (K : ℝ) ^ 4 + 1131686 * (K : ℝ) ^ 3 - 127173 * (K : ℝ) ^ 2 - 877340 * (K : ℝ) + 438670) / 840) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 19) =
        ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * (42 * (K : ℝ) ^ 16 + 336 * (K : ℝ) ^ 15 + 616 * (K : ℝ) ^ 14 - 1568 * (K : ℝ) ^ 13 - 4263 * (K : ℝ) ^ 12 + 10094 * (K : ℝ) ^ 11 + 22835 * (K : ℝ) ^ 10 - 55764 * (K : ℝ) ^ 9 - 87665 * (K : ℝ) ^ 8 + 231094 * (K : ℝ) ^ 7 + 213337 * (K : ℝ) ^ 6 - 657768 * (K : ℝ) ^ 5 - 236959 * (K : ℝ) ^ 4 + 1131686 * (K : ℝ) ^ 3 - 127173 * (K : ℝ) ^ 2 - 877340 * (K : ℝ) + 438670) / 840) := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 19 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 19 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Tenth index-weighted binomial generating identities -/

set_option maxHeartbeats 1280000000 in
theorem binomial_tenth_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 10 + 1),
      (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 *
        (A * x) ^ k * B ^ (K + 10 - k)) =
      ((K : ℝ) + 10) * ((A * x) ^ 1 * (B + A * x) ^ (K + 9) + 511 * ((K : ℝ) + 9) * (A * x) ^ 2 * (B + A * x) ^ (K + 8) + 9330 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * (A * x) ^ 3 * (B + A * x) ^ (K + 7) + 34105 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * (A * x) ^ 4 * (B + A * x) ^ (K + 6) + 42525 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 5 * (B + A * x) ^ (K + 5) + 22827 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 6 * (B + A * x) ^ (K + 4) + 5880 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 7 * (B + A * x) ^ (K + 3) + 750 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 8 * (B + A * x) ^ (K + 2) + 45 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 9 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 10 * (B + A * x) ^ (K + 0)) := by
  have h1 := binomial_falling_pow_sum A B x (K + 10) 1 (by omega)
  have h2 := binomial_falling_pow_sum A B x (K + 10) 2 (by omega)
  have h3 := binomial_falling_pow_sum A B x (K + 10) 3 (by omega)
  have h4 := binomial_falling_pow_sum A B x (K + 10) 4 (by omega)
  have h5 := binomial_falling_pow_sum A B x (K + 10) 5 (by omega)
  have h6 := binomial_falling_pow_sum A B x (K + 10) 6 (by omega)
  have h7 := binomial_falling_pow_sum A B x (K + 10) 7 (by omega)
  have h8 := binomial_falling_pow_sum A B x (K + 10) 8 (by omega)
  have h9 := binomial_falling_pow_sum A B x (K + 10) 9 (by omega)
  have h10 := binomial_falling_pow_sum A B x (K + 10) 10 (by omega)
  have e1 : K + 10 - 1 = K + 9 := by omega
  have e2 : K + 10 - 2 = K + 8 := by omega
  have e3 : K + 10 - 3 = K + 7 := by omega
  have e4 : K + 10 - 4 = K + 6 := by omega
  have e5 : K + 10 - 5 = K + 5 := by omega
  have e6 : K + 10 - 6 = K + 4 := by omega
  have e7 : K + 10 - 7 = K + 3 := by omega
  have e8 : K + 10 - 8 = K + 2 := by omega
  have e9 : K + 10 - 9 = K + 1 := by omega
  have e10 : K + 10 - 10 = K := by omega
  calc
    (∑ k ∈ Finset.range (K + 10 + 1),
        (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 *
          (A * x) ^ k * B ^ (K + 10 - k)) =
        (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 10 * (A * x) ^ k * B ^ (K + 10 - k)) + 45 * (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 9 * (A * x) ^ k * B ^ (K + 10 - k)) + 750 * (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 8 * (A * x) ^ k * B ^ (K + 10 - k)) + 5880 * (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 7 * (A * x) ^ k * B ^ (K + 10 - k)) + 22827 * (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 6 * (A * x) ^ k * B ^ (K + 10 - k)) + 42525 * (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 5 * (A * x) ^ k * B ^ (K + 10 - k)) + 34105 * (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 4 * (A * x) ^ k * B ^ (K + 10 - k)) + 9330 * (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 3 * (A * x) ^ k * B ^ (K + 10 - k)) + 511 * (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 2 * (A * x) ^ k * B ^ (K + 10 - k)) + (∑ k ∈ Finset.range (K + 10 + 1), (Nat.choose (K + 10) k : ℝ) * binomialFalling (k : ℝ) 1 * (A * x) ^ k * B ^ (K + 10 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [binomialFalling]
      ring
    _ = binomialFalling ((K + 10 : ℕ) : ℝ) 10 * (A * x) ^ 10 * (B + A * x) ^ (K + 10 - 10) + 45 * (binomialFalling ((K + 10 : ℕ) : ℝ) 9 * (A * x) ^ 9 * (B + A * x) ^ (K + 10 - 9)) + 750 * (binomialFalling ((K + 10 : ℕ) : ℝ) 8 * (A * x) ^ 8 * (B + A * x) ^ (K + 10 - 8)) + 5880 * (binomialFalling ((K + 10 : ℕ) : ℝ) 7 * (A * x) ^ 7 * (B + A * x) ^ (K + 10 - 7)) + 22827 * (binomialFalling ((K + 10 : ℕ) : ℝ) 6 * (A * x) ^ 6 * (B + A * x) ^ (K + 10 - 6)) + 42525 * (binomialFalling ((K + 10 : ℕ) : ℝ) 5 * (A * x) ^ 5 * (B + A * x) ^ (K + 10 - 5)) + 34105 * (binomialFalling ((K + 10 : ℕ) : ℝ) 4 * (A * x) ^ 4 * (B + A * x) ^ (K + 10 - 4)) + 9330 * (binomialFalling ((K + 10 : ℕ) : ℝ) 3 * (A * x) ^ 3 * (B + A * x) ^ (K + 10 - 3)) + 511 * (binomialFalling ((K + 10 : ℕ) : ℝ) 2 * (A * x) ^ 2 * (B + A * x) ^ (K + 10 - 2)) + binomialFalling ((K + 10 : ℕ) : ℝ) 1 * (A * x) ^ 1 * (B + A * x) ^ (K + 10 - 1) := by
      rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    _ = _ := by
      simp only [binomialFalling]
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
      push_cast
      ring

/-- Explicit closed form for the tenth index-weighted geometric binomial sum,
including the extra shifted power on both rates. -/
noncomputable def waitWeightTenthBinomialClosedForm (A B x : ℝ) (K : ℕ) : ℝ :=
  A * B * (((K : ℝ) + 10) * ((A * x) ^ 1 * (B + A * x) ^ (K + 9) + 511 * ((K : ℝ) + 9) * (A * x) ^ 2 * (B + A * x) ^ (K + 8) + 9330 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * (A * x) ^ 3 * (B + A * x) ^ (K + 7) + 34105 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * (A * x) ^ 4 * (B + A * x) ^ (K + 6) + 42525 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 5 * (B + A * x) ^ (K + 5) + 22827 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 6 * (B + A * x) ^ (K + 4) + 5880 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 7 * (B + A * x) ^ (K + 3) + 750 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 8 * (B + A * x) ^ (K + 2) + 45 * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 9 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 10 * (B + A * x) ^ (K + 0)))

/-- Tenth index-weighted binomial sum with an extra shifted power on both rates. -/
theorem binomial_tenth_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 10 + 1),
      (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
        A ^ (k + 1) * B ^ (K + 10 - k + 1)) =
      waitWeightTenthBinomialClosedForm A B x K := by
  have hfac : ∀ k ∈ Finset.range (K + 10 + 1),
      (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
          A ^ (k + 1) * B ^ (K + 10 - k + 1) =
        A * B * ((Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 *
          (A * x) ^ k * B ^ (K + 10 - k)) := by
    intro k hk
    have hk' : k ≤ K + 10 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 10 - k + 1 = (K + 10 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 10 - k), mul_pow A x k]
    ring
  calc
    (∑ k ∈ Finset.range (K + 10 + 1),
        (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
          A ^ (k + 1) * B ^ (K + 10 - k + 1)) =
        ∑ k ∈ Finset.range (K + 10 + 1),
          A * B * ((Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 *
            (A * x) ^ k * B ^ (K + 10 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 10 + 1),
          ((Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 *
            (A * x) ^ k * B ^ (K + 10 - k)) := by
      rw [Finset.mul_sum]
    _ = waitWeightTenthBinomialClosedForm A B x K := by
      rw [waitWeightTenthBinomialClosedForm, binomial_tenth_pow_sum]

/-- All-order tenth index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_tenth_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 10 + 1),
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
            waitWeight a g k) =
      waitWeightTenthBinomialClosedForm a 1 x K -
        waitWeightTenthBinomialClosedForm g 1 x K := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 10 + 1),
            (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 10 + 1),
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 10 + 1),
      (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_tenth_mul_pow_sum a 1 x K
  have hg := binomial_tenth_mul_pow_sum g 1 x K
  simp only [one_pow, mul_one] at ha hg
  rw [ha, hg]

/-- Value of the tenth index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_tenth_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 10 + 1),
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 *
            waitWeight a g k) =
      waitWeightTenthBinomialClosedForm a 1 1 K -
        waitWeightTenthBinomialClosedForm g 1 1 K := by
  have h := waitWeight_binomial_tenth_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order tenth index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_tenth_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 10 + 1),
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 10 - k)) =
      waitWeightTenthBinomialClosedForm a b x K -
        waitWeightTenthBinomialClosedForm a h x K -
        waitWeightTenthBinomialClosedForm g b x K +
        waitWeightTenthBinomialClosedForm g h x K := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 10 + 1),
            (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 10 - k)) =
        ∑ k ∈ Finset.range (K + 10 + 1),
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 10 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 10 + 1),
      (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 10 - k)) =
        (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
            a ^ (k + 1) * b ^ (K + 10 - k + 1) -
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
            a ^ (k + 1) * h ^ (K + 10 - k + 1) -
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
            g ^ (k + 1) * b ^ (K + 10 - k + 1) +
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 * x ^ k *
            g ^ (k + 1) * h ^ (K + 10 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 10 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_tenth_mul_pow_sum a b x K,
    binomial_tenth_mul_pow_sum a h x K,
    binomial_tenth_mul_pow_sum g b x K,
    binomial_tenth_mul_pow_sum g h x K]

/-- Value of the tenth index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_tenth_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 10 + 1),
          (Nat.choose (K + 10) k : ℝ) * (k : ℝ) ^ 10 *
            waitWeight a g k * waitWeight b h (K + 10 - k)) =
      waitWeightTenthBinomialClosedForm a b 1 K -
        waitWeightTenthBinomialClosedForm a h 1 K -
        waitWeightTenthBinomialClosedForm g b 1 K +
        waitWeightTenthBinomialClosedForm g h 1 K := by
  have h := waitWeight_binomial_cross_tenth_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightNineteenthMomentAndTenthBinomialIndexMoments
