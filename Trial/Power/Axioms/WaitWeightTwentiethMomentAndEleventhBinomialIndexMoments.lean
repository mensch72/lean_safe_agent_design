import Trial.Power.Axioms.WaitWeightNineteenthMomentAndTenthBinomialIndexMoments

/-!
# Twentieth wait-weight moment and eleventh index-weighted binomial moments

This file proves the exact division-free twentieth wait-weight moment, its
correction-polynomial recursion and diagonal Faulhaber form. It also proves
all-order eleventh index-weighted binomial generating identities for a single
wait-weight sequence and for cross-convolutions, with `x = 1` specialisations.

The binomial development reuses the general falling-factorial summation lemma
and expands the eleventh power with Stirling coefficients
`1, 1023, 28501, 145750, 246730, 179487, 63987, 11880, 1155, 55, 1`. All identities hold for
arbitrary real rates and every horizon.
-/

namespace SafeAgents.TwoRates.WaitWeightTwentiethMomentAndEleventhBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments

set_option maxRecDepth 10000

/-! ## Twentieth moment -/

/-- The Eulerian polynomial in the twentieth-moment identity. -/
noncomputable def waitWeightTwentiethP (a g : ℝ) : ℝ :=
a^19 + 1048555 * a^18 * g + 3464764515 * a^17 * g^2 + 1026509354985 * a^16 * g^3 + 73008517581444 * a^15 * g^4 + 1879708669896492 * a^14 * g^5 + 21598596303099900 * a^13 * g^6 + 124748182104463860 * a^12 * g^7 + 388588260723953310 * a^11 * g^8 + 679562217794156938 * a^10 * g^9 + 679562217794156938 * a^9 * g^10 + 388588260723953310 * a^8 * g^11 + 124748182104463860 * a^7 * g^12 + 21598596303099900 * a^6 * g^13 + 1879708669896492 * a^5 * g^14 + 73008517581444 * a^4 * g^15 + 1026509354985 * a^3 * g^16 + 3464764515 * a^2 * g^17 + 1048555 * a * g^18 + g^19

set_option maxHeartbeats 25600000000 in
/-- The polynomial `Q` in the twentieth-moment identity. -/
noncomputable def waitWeightTwentiethQ (a g : ℝ) (K : ℕ) : ℝ :=
  waitWeightTwentiethP a g
  + (K : ℝ) ^ 1 * (a - g) ^ 1 * (19 * a^18 + 9436824 * a^17 * g + 19580190249 * a^16 * g^2 + 4027716658944 * a^15 * g^3 + 206942402767500 * a^14 * g^4 + 3903121289967648 * a^13 * g^5 + 32863025024388468 * a^12 * g^6 + 137827735620113088 * a^11 * g^7 + 306485086238026938 * a^10 * g^8 + 373077131556130000 * a^9 * g^9 + 250760525103840222 * a^8 * g^10 + 91885157080075392 * a^7 * g^11 + 17695475013132252 * a^6 * g^12 + 1672766267128992 * a^5 * g^13 + 68980800922500 * a^4 * g^14 + 1006929164736 * a^3 * g^15 + 3455327691 * a^2 * g^16 + 1048536 * a * g^17 + g^18)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (171 * a^17 + 40367097 * a^16 * g + 53123762408 * a^15 * g^2 + 7692036592464 * a^14 * g^3 + 290003832368964 * a^13 * g^4 + 4073778044534996 * a^12 * g^5 + 25550197138533528 * a^11 * g^6 + 78997355422313760 * a^10 * g^7 + 126935544162610322 * a^9 * g^8 + 108281687584803822 * a^8 * g^9 + 48796056384856920 * a^7 * g^10 + 11250343423168528 * a^6 * g^11 + 1241763912169956 * a^5 * g^12 + 58251843584964 * a^4 * g^13 + 937672151464 * a^3 * g^14 + 3406572288 * a^2 * g^15 + 1048347 * a * g^16 + g^17)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (969 * a^16 + 109035432 * a^15 * g + 91515635824 * a^14 * g^2 + 9357434416360 * a^13 * g^3 + 258976365255796 * a^12 * g^4 + 2702911169236280 * a^11 * g^5 + 12556158391865072 * a^10 * g^6 + 28335237400873112 * a^9 * g^7 + 32374727189009790 * a^8 * g^8 + 18869474035527768 * a^7 * g^9 + 5476862011833168 * a^6 * g^10 + 744231437180120 * a^5 * g^11 + 42090288218564 * a^4 * g^12 + 796400006600 * a^3 * g^13 + 3258217936 * a^2 * g^14 + 1047208 * a * g^15 + g^16)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (3876 * a^15 + 208407999 * a^14 * g + 111856921700 * a^13 * g^2 + 8061175565815 * a^12 * g^3 + 162766601079924 * a^11 * g^4 + 1249205118002299 * a^10 * g^5 + 4233302724307892 * a^9 * g^6 + 6822726117361155 * a^8 * g^7 + 5372659722277740 * a^7 * g^8 + 2043441684920637 * a^6 * g^9 + 355929359246124 * a^5 * g^10 + 25379712835909 * a^4 * g^11 + 596177677820 * a^3 * g^12 + 2941820745 * a^2 * g^13 + 1042364 * a * g^14 + g^15)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (11628 * a^14 + 299390637 * a^13 * g + 102781222393 * a^12 * g^2 + 5190407156226 * a^11 * g^3 + 75623028569886 * a^10 * g^4 + 419872501947299 * a^9 * g^5 + 1014323103403551 * a^8 * g^6 + 1130238812128284 * a^7 * g^7 + 585332415614688 * a^6 * g^8 + 135345322073763 * a^5 * g^9 + 12615185321223 * a^4 * g^10 + 384273984962 * a^3 * g^11 + 2435060598 * a^2 * g^12 + 1026861 * a * g^13 + g^14)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (27132 * a^13 + 335098935 * a^12 * g + 73420167182 * a^11 * g^2 + 2573415076316 * a^10 * g^3 + 26631113209430 * a^9 * g^4 + 104563479832011 * a^8 * g^5 + 174403161754380 * a^7 * g^6 + 128327134952016 * a^6 * g^7 + 40799587907208 * a^5 * g^8 + 5134992536445 * a^4 * g^9 + 210209280582 * a^3 * g^10 + 1801586260 * a^2 * g^11 + 988102 * a * g^12 + g^13)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (50388 * a^12 + 298910013 * a^11 * g + 41587102351 * a^10 * g^2 + 997925070035 * a^9 * g^3 + 7179596453805 * a^8 * g^4 + 19331895921954 * a^7 * g^5 + 21300067917654 * a^6 * g^6 + 9688712265798 * a^5 * g^7 + 1701908951790 * a^4 * g^8 + 96669459345 * a^3 * g^9 + 1168538283 * a^2 * g^10 + 910583 * a * g^11 + g^12)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (75582 * a^11 + 215501079 * a^10 * g + 18876196598 * a^9 * g^2 + 304293806013 * a^8 * g^3 + 1478835521988 * a^7 * g^4 + 2618612267454 * a^6 * g^5 + 1790217017220 * a^5 * g^6 + 455642921202 * a^4 * g^7 + 37076648862 * a^3 * g^8 + 654987387 * a^2 * g^9 + 784614 * a * g^10 + g^11)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (92378 * a^10 + 126557859 * a^9 * g + 6887271781 * a^8 * g^2 + 72691310248 * a^7 * g^3 + 229469415700 * a^6 * g^4 + 251901842326 * a^5 * g^5 + 97298452546 * a^4 * g^6 + 11753375824 * a^3 * g^7 + 313637482 * a^2 * g^8 + 616655 * a * g^9 + g^10)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (92378 * a^9 + 60692347 * a^8 * g + 2012147606 * a^7 * g^2 + 13420290510 * a^6 * g^3 + 26046638434 * a^5 * g^4 + 16240559732 * a^4 * g^5 + 3041560338 * a^3 * g^6 + 126911554 * a^2 * g^7 + 431900 * a * g^8 + g^9)
  + (K : ℝ) ^ 11 * (a - g) ^ 11 * (75582 * a^8 + 23699155 * a^7 * g + 465111229 * a^6 * g^2 + 1864603359 * a^5 * g^3 + 2051637325 * a^4 * g^4 + 630860233 * a^3 * g^5 + 42859575 * a^2 * g^6 + 263941 * a * g^7 + g^8)
  + (K : ℝ) ^ 12 * (a - g) ^ 12 * (50388 * a^7 + 7465823 * a^6 * g + 83143804 * a^5 * g^2 + 186065875 * a^4 * g^3 + 101953980 * a^3 * g^4 + 11882957 * a^2 * g^5 + 137972 * a * g^6 + g^7)
  + (K : ℝ) ^ 13 * (a - g) ^ 13 * (27132 * a^6 + 1863709 * a^5 * g + 11046225 * a^4 * g^2 + 12268670 * a^3 * g^3 + 2641010 * a^2 * g^4 + 60453 * a * g^5 + g^6)
  + (K : ℝ) ^ 14 * (a - g) ^ 14 * (11628 * a^5 + 357239 * a^4 * g + 1016534 * a^3 * g^2 + 453384 * a^2 * g^3 + 21694 * a * g^4 + g^5)
  + (K : ℝ) ^ 15 * (a - g) ^ 15 * (3876 * a^4 + 49741 * a^3 * g + 56471 * a^2 * g^2 + 6191 * a * g^3 + g^4)
  + (K : ℝ) ^ 16 * (a - g) ^ 16 * (969 * a^3 + 4523 * a^2 * g + 1347 * a * g^2 + g^3)
  + (K : ℝ) ^ 17 * (a - g) ^ 17 * (171 * a^2 + 208 * a * g + g^2)
  + (K : ℝ) ^ 18 * (a - g) ^ 18 * (19 * a + g)
  + (K : ℝ) ^ 19 * (a - g) ^ 19

set_option maxHeartbeats 25600000000 in
/-- Recursion satisfied by the twentieth-moment correction polynomial `Q`. -/
theorem waitWeightTwentiethQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightTwentiethQ a g (K + 1) =
      g * waitWeightTwentiethP a g +
        a * ((K : ℝ) + 1) * waitWeightTwentiethQ a g K -
          (a - g) ^ 20 * ((K : ℝ) + 1) ^ 20 := by
  simp only [waitWeightTwentiethQ, waitWeightTwentiethP]
  push_cast
  ring

set_option maxHeartbeats 12800000000 in
/-- The exact twentieth-moment identity for wait weights. No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_twentiethMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 20 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 20 * g ^ t * a ^ (K - t)) =
      g * waitWeightTwentiethP a g * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightTwentiethQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightTwentiethQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 20 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 20 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 20 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 20 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 20 * g ^ (K + 1) := by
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
          (a - g) ^ 20 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 20 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 20 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 20 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightTwentiethQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightTwentiethQ a g (K + 1) =
          g ^ (K + 1) * (g * waitWeightTwentiethP a g) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightTwentiethQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 20 * ((K : ℝ) + 1) ^ 20) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightTwentiethQ a g (K + 1) =
              g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                waitWeightTwentiethQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * waitWeightTwentiethP a g +
                a * ((K : ℝ) + 1) * waitWeightTwentiethQ a g K -
                  (a - g) ^ 20 * ((K : ℝ) + 1) ^ 20) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 256000000 in
/-- On the diagonal `a = g`, the twentieth moment is the classical sum of
twentieth powers times `a ^ K`. -/
theorem waitWeight_twentiethMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 20 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) * (165 * (K : ℝ) ^ 18 + 1485 * (K : ℝ) ^ 17 + 3465 * (K : ℝ) ^ 16 - 5940 * (K : ℝ) ^ 15 - 25740 * (K : ℝ) ^ 14 + 41580 * (K : ℝ) ^ 13 + 163680 * (K : ℝ) ^ 12 - 266310 * (K : ℝ) ^ 11 - 801570 * (K : ℝ) ^ 10 + 1335510 * (K : ℝ) ^ 9 + 2806470 * (K : ℝ) ^ 8 - 4877460 * (K : ℝ) ^ 7 - 6362660 * (K : ℝ) ^ 6 + 11982720 * (K : ℝ) ^ 5 + 7591150 * (K : ℝ) ^ 4 - 17378085 * (K : ℝ) ^ 3 - 1540967 * (K : ℝ) ^ 2 + 11000493 * (K : ℝ) - 3666831) / 6930) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 20) =
        ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) * (165 * (K : ℝ) ^ 18 + 1485 * (K : ℝ) ^ 17 + 3465 * (K : ℝ) ^ 16 - 5940 * (K : ℝ) ^ 15 - 25740 * (K : ℝ) ^ 14 + 41580 * (K : ℝ) ^ 13 + 163680 * (K : ℝ) ^ 12 - 266310 * (K : ℝ) ^ 11 - 801570 * (K : ℝ) ^ 10 + 1335510 * (K : ℝ) ^ 9 + 2806470 * (K : ℝ) ^ 8 - 4877460 * (K : ℝ) ^ 7 - 6362660 * (K : ℝ) ^ 6 + 11982720 * (K : ℝ) ^ 5 + 7591150 * (K : ℝ) ^ 4 - 17378085 * (K : ℝ) ^ 3 - 1540967 * (K : ℝ) ^ 2 + 11000493 * (K : ℝ) - 3666831) / 6930) := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 20 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 20 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Eleventh index-weighted binomial generating identities -/

set_option maxHeartbeats 2560000000 in
theorem binomial_eleventh_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 11 + 1),
      (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 *
        (A * x) ^ k * B ^ (K + 11 - k)) =
      ((K : ℝ) + 11) * ((A * x) ^ 1 * (B + A * x) ^ (K + 10) + 1023 * ((K : ℝ) + 10) * (A * x) ^ 2 * (B + A * x) ^ (K + 9) + 28501 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * (A * x) ^ 3 * (B + A * x) ^ (K + 8) + 145750 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * (A * x) ^ 4 * (B + A * x) ^ (K + 7) + 246730 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * (A * x) ^ 5 * (B + A * x) ^ (K + 6) + 179487 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 6 * (B + A * x) ^ (K + 5) + 63987 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 7 * (B + A * x) ^ (K + 4) + 11880 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 8 * (B + A * x) ^ (K + 3) + 1155 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 9 * (B + A * x) ^ (K + 2) + 55 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 10 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 11 * (B + A * x) ^ (K + 0)) := by
  have h1 := binomial_falling_pow_sum A B x (K + 11) 1 (by omega)
  have h2 := binomial_falling_pow_sum A B x (K + 11) 2 (by omega)
  have h3 := binomial_falling_pow_sum A B x (K + 11) 3 (by omega)
  have h4 := binomial_falling_pow_sum A B x (K + 11) 4 (by omega)
  have h5 := binomial_falling_pow_sum A B x (K + 11) 5 (by omega)
  have h6 := binomial_falling_pow_sum A B x (K + 11) 6 (by omega)
  have h7 := binomial_falling_pow_sum A B x (K + 11) 7 (by omega)
  have h8 := binomial_falling_pow_sum A B x (K + 11) 8 (by omega)
  have h9 := binomial_falling_pow_sum A B x (K + 11) 9 (by omega)
  have h10 := binomial_falling_pow_sum A B x (K + 11) 10 (by omega)
  have h11 := binomial_falling_pow_sum A B x (K + 11) 11 (by omega)
  have e1 : K + 11 - 1 = K + 10 := by omega
  have e2 : K + 11 - 2 = K + 9 := by omega
  have e3 : K + 11 - 3 = K + 8 := by omega
  have e4 : K + 11 - 4 = K + 7 := by omega
  have e5 : K + 11 - 5 = K + 6 := by omega
  have e6 : K + 11 - 6 = K + 5 := by omega
  have e7 : K + 11 - 7 = K + 4 := by omega
  have e8 : K + 11 - 8 = K + 3 := by omega
  have e9 : K + 11 - 9 = K + 2 := by omega
  have e10 : K + 11 - 10 = K + 1 := by omega
  have e11 : K + 11 - 11 = K + 0 := by omega
  calc
    (∑ k ∈ Finset.range (K + 11 + 1),
        (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 *
          (A * x) ^ k * B ^ (K + 11 - k)) =
        (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 11 * (A * x) ^ k * B ^ (K + 11 - k)) + 55 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 10 * (A * x) ^ k * B ^ (K + 11 - k)) + 1155 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 9 * (A * x) ^ k * B ^ (K + 11 - k)) + 11880 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 8 * (A * x) ^ k * B ^ (K + 11 - k)) + 63987 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 7 * (A * x) ^ k * B ^ (K + 11 - k)) + 179487 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 6 * (A * x) ^ k * B ^ (K + 11 - k)) + 246730 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 5 * (A * x) ^ k * B ^ (K + 11 - k)) + 145750 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 4 * (A * x) ^ k * B ^ (K + 11 - k)) + 28501 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 3 * (A * x) ^ k * B ^ (K + 11 - k)) + 1023 * (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 2 * (A * x) ^ k * B ^ (K + 11 - k)) + (∑ k ∈ Finset.range (K + 11 + 1), (Nat.choose (K + 11) k : ℝ) * binomialFalling (k : ℝ) 1 * (A * x) ^ k * B ^ (K + 11 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [binomialFalling]
      ring
    _ = binomialFalling ((K + 11 : ℕ) : ℝ) 11 * (A * x) ^ 11 * (B + A * x) ^ (K + 11 - 11) + 55 * (binomialFalling ((K + 11 : ℕ) : ℝ) 10 * (A * x) ^ 10 * (B + A * x) ^ (K + 11 - 10)) + 1155 * (binomialFalling ((K + 11 : ℕ) : ℝ) 9 * (A * x) ^ 9 * (B + A * x) ^ (K + 11 - 9)) + 11880 * (binomialFalling ((K + 11 : ℕ) : ℝ) 8 * (A * x) ^ 8 * (B + A * x) ^ (K + 11 - 8)) + 63987 * (binomialFalling ((K + 11 : ℕ) : ℝ) 7 * (A * x) ^ 7 * (B + A * x) ^ (K + 11 - 7)) + 179487 * (binomialFalling ((K + 11 : ℕ) : ℝ) 6 * (A * x) ^ 6 * (B + A * x) ^ (K + 11 - 6)) + 246730 * (binomialFalling ((K + 11 : ℕ) : ℝ) 5 * (A * x) ^ 5 * (B + A * x) ^ (K + 11 - 5)) + 145750 * (binomialFalling ((K + 11 : ℕ) : ℝ) 4 * (A * x) ^ 4 * (B + A * x) ^ (K + 11 - 4)) + 28501 * (binomialFalling ((K + 11 : ℕ) : ℝ) 3 * (A * x) ^ 3 * (B + A * x) ^ (K + 11 - 3)) + 1023 * (binomialFalling ((K + 11 : ℕ) : ℝ) 2 * (A * x) ^ 2 * (B + A * x) ^ (K + 11 - 2)) + binomialFalling ((K + 11 : ℕ) : ℝ) 1 * (A * x) ^ 1 * (B + A * x) ^ (K + 11 - 1) := by
      rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    _ = _ := by
      simp only [binomialFalling]
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
      push_cast
      ring

/-- Explicit closed form for the eleventh index-weighted geometric binomial sum,
including the extra shifted power on both rates. -/
noncomputable def waitWeightEleventhBinomialClosedForm (A B x : ℝ) (K : ℕ) : ℝ :=
  A * B * (((K : ℝ) + 11) * ((A * x) ^ 1 * (B + A * x) ^ (K + 10) + 1023 * ((K : ℝ) + 10) * (A * x) ^ 2 * (B + A * x) ^ (K + 9) + 28501 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * (A * x) ^ 3 * (B + A * x) ^ (K + 8) + 145750 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * (A * x) ^ 4 * (B + A * x) ^ (K + 7) + 246730 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * (A * x) ^ 5 * (B + A * x) ^ (K + 6) + 179487 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 6 * (B + A * x) ^ (K + 5) + 63987 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 7 * (B + A * x) ^ (K + 4) + 11880 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 8 * (B + A * x) ^ (K + 3) + 1155 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 9 * (B + A * x) ^ (K + 2) + 55 * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 10 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 11 * (B + A * x) ^ (K + 0)))

/-- Eleventh index-weighted binomial sum with an extra shifted power on both rates. -/
theorem binomial_eleventh_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 11 + 1),
      (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
        A ^ (k + 1) * B ^ (K + 11 - k + 1)) =
      waitWeightEleventhBinomialClosedForm A B x K := by
  have hfac : ∀ k ∈ Finset.range (K + 11 + 1),
      (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
          A ^ (k + 1) * B ^ (K + 11 - k + 1) =
        A * B * ((Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 *
          (A * x) ^ k * B ^ (K + 11 - k)) := by
    intro k hk
    have hk' : k ≤ K + 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 11 - k + 1 = (K + 11 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 11 - k), mul_pow A x k]
    ring
  calc
    (∑ k ∈ Finset.range (K + 11 + 1),
        (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
          A ^ (k + 1) * B ^ (K + 11 - k + 1)) =
        ∑ k ∈ Finset.range (K + 11 + 1),
          A * B * ((Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 *
            (A * x) ^ k * B ^ (K + 11 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 11 + 1),
          ((Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 *
            (A * x) ^ k * B ^ (K + 11 - k)) := by
      rw [Finset.mul_sum]
    _ = waitWeightEleventhBinomialClosedForm A B x K := by
      rw [waitWeightEleventhBinomialClosedForm, binomial_eleventh_pow_sum]

/-- All-order eleventh index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_eleventh_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 11 + 1),
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
            waitWeight a g k) =
      waitWeightEleventhBinomialClosedForm a 1 x K -
        waitWeightEleventhBinomialClosedForm g 1 x K := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 11 + 1),
            (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 11 + 1),
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 11 + 1),
      (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_eleventh_mul_pow_sum a 1 x K
  have hg := binomial_eleventh_mul_pow_sum g 1 x K
  simp only [one_pow, mul_one] at ha hg
  rw [ha, hg]

/-- Value of the eleventh index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_eleventh_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 11 + 1),
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 *
            waitWeight a g k) =
      waitWeightEleventhBinomialClosedForm a 1 1 K -
        waitWeightEleventhBinomialClosedForm g 1 1 K := by
  have h := waitWeight_binomial_eleventh_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order eleventh index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_eleventh_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 11 + 1),
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 11 - k)) =
      waitWeightEleventhBinomialClosedForm a b x K -
        waitWeightEleventhBinomialClosedForm a h x K -
        waitWeightEleventhBinomialClosedForm g b x K +
        waitWeightEleventhBinomialClosedForm g h x K := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 11 + 1),
            (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 11 - k)) =
        ∑ k ∈ Finset.range (K + 11 + 1),
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 11 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 11 + 1),
      (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 11 - k)) =
        (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
            a ^ (k + 1) * b ^ (K + 11 - k + 1) -
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
            a ^ (k + 1) * h ^ (K + 11 - k + 1) -
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
            g ^ (k + 1) * b ^ (K + 11 - k + 1) +
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 * x ^ k *
            g ^ (k + 1) * h ^ (K + 11 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 11 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_eleventh_mul_pow_sum a b x K,
    binomial_eleventh_mul_pow_sum a h x K,
    binomial_eleventh_mul_pow_sum g b x K,
    binomial_eleventh_mul_pow_sum g h x K]

/-- Value of the eleventh index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_eleventh_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 11 + 1),
          (Nat.choose (K + 11) k : ℝ) * (k : ℝ) ^ 11 *
            waitWeight a g k * waitWeight b h (K + 11 - k)) =
      waitWeightEleventhBinomialClosedForm a b 1 K -
        waitWeightEleventhBinomialClosedForm a h 1 K -
        waitWeightEleventhBinomialClosedForm g b 1 K +
        waitWeightEleventhBinomialClosedForm g h 1 K := by
  have h := waitWeight_binomial_cross_eleventh_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightTwentiethMomentAndEleventhBinomialIndexMoments
