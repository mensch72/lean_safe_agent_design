import Trial.Power.Axioms.WaitWeightTwentiethMomentAndEleventhBinomialIndexMoments

/-!
# Twenty-first wait-weight moment and twelfth index-weighted binomial moments

This file proves the exact division-free twenty-first wait-weight moment, its
Eulerian and correction polynomials and correction-polynomial recursion, and
its diagonal Faulhaber form.  It also proves all-order twelfth index-weighted
binomial generating identities for a single wait-weight sequence and for
cross-convolutions, with `x = 1` specialisations.

The binomial development expands the twelfth power with Stirling coefficients
`1, 2047, 86526, 611501, 1379400, 1323652, 627396, 159027, 22275, 1705, 66, 1`.
All identities hold for arbitrary real rates and every horizon.
-/

namespace SafeAgents.TwoRates.WaitWeightTwentyFirstMomentAndTwelfthBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments

set_option maxRecDepth 10000

/-! ## Twenty-first moment -/

/-- The Eulerian polynomial in the twenty-first-moment identity. -/
noncomputable def waitWeightTwentyFirstP (a g : ℝ) : ℝ :=
a^20 + 2097130 * a^19 * g + 10414216090 * a^18 * g^2 + 4168403181210 * a^17 * g^3 + 382493246941965 * a^16 * g^4 + 12446388300682056 * a^15 * g^5 + 179385804170146680 * a^14 * g^6 + 1300365805079109480 * a^13 * g^7 + 5119020713873609970 * a^12 * g^8 + 11458681306629009100 * a^11 * g^9 + 14950368791471452636 * a^10 * g^10 + 11458681306629009100 * a^9 * g^11 + 5119020713873609970 * a^8 * g^12 + 1300365805079109480 * a^7 * g^13 + 179385804170146680 * a^6 * g^14 + 12446388300682056 * a^5 * g^15 + 382493246941965 * a^4 * g^16 + 4168403181210 * a^3 * g^17 + 10414216090 * a^2 * g^18 + 2097130 * a * g^19 + g^20

set_option maxHeartbeats 51200000000 in
/-- The polynomial `Q` in the twenty-first-moment identity. -/
noncomputable def waitWeightTwentyFirstQ (a g : ℝ) (K : ℕ) : ℝ :=
  waitWeightTwentyFirstP a g
  + (K : ℝ) ^ 1 * (a - g) ^ 1 * (20 * a^19 + 19922545 * a^18 * g + 62365761270 * a^17 * g^2 + 17450659034745 * a^16 * g^3 + 1168136281303104 * a^15 * g^4 + 28195630048447380 * a^14 * g^5 + 302380348243398600 * a^13 * g^6 + 1621726367358030180 * a^12 * g^7 + 4663059128687439720 * a^11 * g^8 + 7475184395735726318 * a^10 * g^9 + 6795622177941569380 * a^9 * g^10 + 3497294346515579790 * a^8 * g^11 + 997985456835710880 * a^7 * g^12 + 151190174121699300 * a^6 * g^13 + 11278252019378952 * a^5 * g^14 + 365042587907220 * a^4 * g^15 + 4106037419940 * a^3 * g^16 + 10394293545 * a^2 * g^17 + 2097110 * a * g^18 + g^19)
  + (K : ℝ) ^ 2 * (a - g) ^ 2 * (190 * a^18 + 90173925 * a^17 * g + 179597351025 * a^16 * g^2 + 35592719464920 * a^15 * g^3 + 1764650076906816 * a^14 * g^4 + 32115839377974156 * a^13 * g^5 + 260599741528543116 * a^12 * g^6 + 1050858747522491976 * a^11 * g^7 + 2238878537924657436 * a^10 * g^8 + 2598313904867661118 * a^9 * g^9 + 1653770646015696918 * a^8 * g^10 + 568461672852096168 * a^7 * g^11 + 101340466410352848 * a^6 * g^12 + 8697111638168268 * a^5 * g^13 + 316053257534316 * a^4 * g^14 + 3874450775736 * a^3 * g^15 + 10286294166 * a^2 * g^16 + 2096901 * a * g^17 + g^18)
  + (K : ℝ) ^ 3 * (a - g) ^ 3 * (1140 * a^17 + 258453465 * a^16 * g + 329306201360 * a^15 * g^2 + 46402993159440 * a^14 * g^3 + 1706532306060624 * a^13 * g^4 + 23398961443022228 * a^12 * g^5 + 143175328743188112 * a^11 * g^6 + 431240838547949376 * a^10 * g^7 + 673325225471556440 * a^9 * g^8 + 555974245452159822 * a^8 * g^9 + 241127856763716144 * a^7 * g^10 + 53042292740328976 * a^6 * g^11 + 5510094844911888 * a^5 * g^12 + 237762596551620 * a^4 * g^13 + 3375745440304 * a^3 * g^14 + 9939763488 * a^2 * g^15 + 2095572 * a * g^16 + g^17)
  + (K : ℝ) ^ 4 * (a - g) ^ 4 * (4845 * a^16 + 525909570 * a^15 * g + 430004112910 * a^14 * g^2 + 43056276661720 * a^13 * g^3 + 1169543477445196 * a^12 * g^4 + 11988574489129238 * a^11 * g^5 + 54681328642043306 * a^10 * g^6 + 121016770858533380 * a^9 * g^7 + 135310473628398690 * a^8 * g^8 + 76912508940678318 * a^7 * g^9 + 21652735073064354 * a^6 * g^10 + 2828434787441648 * a^5 * g^11 + 151359449373860 * a^4 * g^12 + 2626118530490 * a^3 * g^13 + 9157494886 * a^2 * g^14 + 2089588 * a * g^15 + g^16)
  + (K : ℝ) ^ 5 * (a - g) ^ 5 * (15504 * a^15 + 807352065 * a^14 * g + 424092667160 * a^13 * g^2 + 30056178859435 * a^12 * g^3 + 597976222647840 * a^11 * g^4 + 4524670415384953 * a^10 * g^5 + 15112416965658440 * a^9 * g^6 + 23979221441615835 * a^8 * g^7 + 18552323147707920 * a^7 * g^8 + 6908889399346395 * a^6 * g^9 + 1171423008148392 * a^5 * g^10 + 80451741940345 * a^4 * g^11 + 1780655420480 * a^3 * g^12 + 7826317995 * a^2 * g^13 + 2069240 * a * g^14 + g^15)
  + (K : ℝ) ^ 6 * (a - g) ^ 6 * (38760 * a^14 + 969941223 * a^13 * g + 327062911159 * a^12 * g^2 + 16291689300492 * a^11 * g^3 + 234512745380196 * a^10 * g^4 + 1286933399824235 * a^9 * g^5 + 3071653074340299 * a^8 * g^6 + 3377678024025072 * a^7 * g^7 + 1722491516491656 * a^6 * g^8 + 390693186974253 * a^5 * g^9 + 35467457553405 * a^4 * g^10 + 1036520861828 * a^3 * g^11 + 6051078444 * a^2 * g^12 + 2014977 * a * g^13 + g^14)
  + (K : ℝ) ^ 7 * (a - g) ^ 7 * (77520 * a^13 + 933523617 * a^12 * g + 201469484378 * a^11 * g^2 + 6980986379966 * a^10 * g^3 + 71510421108770 * a^9 * g^4 + 277991626994175 * a^8 * g^5 + 458826908631636 * a^7 * g^6 + 333637240584324 * a^6 * g^7 + 104560329802308 * a^5 * g^8 + 12909322937055 * a^4 * g^9 + 513071579730 * a^3 * g^10 + 4149589822 * a^2 * g^11 + 1898698 * a * g^12 + g^13)
  + (K : ℝ) ^ 8 * (a - g) ^ 8 * (125970 * a^12 + 730743573 * a^11 * g + 100370702935 * a^10 * g^2 + 2384986063469 * a^9 * g^3 + 17008124511849 * a^8 * g^4 + 45395418180594 * a^7 * g^5 + 49543260642918 * a^6 * g^6 + 22284940721514 * a^5 * g^7 + 3858170476356 * a^4 * g^8 + 214449279801 * a^3 * g^9 + 2487143811 * a^2 * g^10 + 1695209 * a * g^11 + g^12)
  + (K : ℝ) ^ 9 * (a - g) ^ 9 * (167960 * a^11 + 469540577 * a^10 * g + 40677032672 * a^9 * g^2 + 650157221253 * a^8 * g^3 + 3135021772224 * a^7 * g^4 + 5506839815610 * a^6 * g^5 + 3730815396672 * a^5 * g^6 + 938863737978 * a^4 * g^7 + 75159513672 * a^3 * g^8 + 1288428901 * a^2 * g^9 + 1401280 * a * g^10 + g^11)
  + (K : ℝ) ^ 10 * (a - g) ^ 10 * (184756 * a^10 + 248773955 * a^9 * g + 13409253375 * a^8 * g^2 + 140457505530 * a^7 * g^3 + 440224350930 * a^6 * g^4 + 479578392888 * a^5 * g^5 + 183551613840 * a^4 * g^6 + 21893349270 * a^3 * g^7 + 571347690 * a^2 * g^8 + 1048565 * a * g^9 + g^10)
  + (K : ℝ) ^ 11 * (a - g) ^ 11 * (167960 * a^9 + 108695313 * a^8 * g + 3573375378 * a^7 * g^2 + 23669371320 * a^6 * g^3 + 45627841854 * a^5 * g^4 + 28232270430 * a^4 * g^5 + 5234158062 * a^3 * g^6 + 214742232 * a^2 * g^7 + 695850 * a * g^8 + g^9)
  + (K : ℝ) ^ 12 * (a - g) ^ 12 * (125970 * a^8 + 38983517 * a^7 * g + 759337579 * a^6 * g^2 + 3024585879 * a^5 * g^3 + 3305670725 * a^4 * g^4 + 1008019915 * a^3 * g^5 + 67591293 * a^2 * g^6 + 401921 * a * g^7 + g^8)
  + (K : ℝ) ^ 13 * (a - g) ^ 13 * (77520 * a^7 + 11356033 * a^6 * g + 125601024 * a^5 * g^2 + 279325455 * a^4 * g^3 + 151965040 * a^3 * g^4 + 17527695 * a^2 * g^5 + 198432 * a * g^6 + g^7)
  + (K : ℝ) ^ 14 * (a - g) ^ 14 * (38760 * a^6 + 2636327 * a^5 * g + 15524783 * a^4 * g^2 + 17131808 * a^3 * g^3 + 3656248 * a^2 * g^4 + 82153 * a * g^5 + g^6)
  + (K : ℝ) ^ 15 * (a - g) ^ 15 * (15504 * a^5 + 472225 * a^4 * g + 1335170 * a^3 * g^2 + 591090 * a^2 * g^3 + 27890 * a * g^4 + g^5)
  + (K : ℝ) ^ 16 * (a - g) ^ 16 * (4845 * a^4 + 61694 * a^3 * g + 69558 * a^2 * g^2 + 7542 * a * g^3 + g^4)
  + (K : ℝ) ^ 17 * (a - g) ^ 17 * (1140 * a^3 + 5281 * a^2 * g + 1558 * a * g^2 + g^3)
  + (K : ℝ) ^ 18 * (a - g) ^ 18 * (190 * a^2 + 229 * a * g + g^2)
  + (K : ℝ) ^ 19 * (a - g) ^ 19 * (20 * a + g)
  + (K : ℝ) ^ 20 * (a - g) ^ 20

set_option maxHeartbeats 51200000000 in
/-- Recursion satisfied by the twenty-first-moment correction polynomial `Q`. -/
theorem waitWeightTwentyFirstQ_rec (a g : ℝ) (K : ℕ) :
    g * ((K : ℝ) + 2) * waitWeightTwentyFirstQ a g (K + 1) =
      g * waitWeightTwentyFirstP a g +
        a * ((K : ℝ) + 1) * waitWeightTwentyFirstQ a g K -
          (a - g) ^ 21 * ((K : ℝ) + 1) ^ 21 := by
  simp only [waitWeightTwentyFirstQ, waitWeightTwentyFirstP]
  push_cast
  ring

set_option maxHeartbeats 25600000000 in
/-- The exact twenty-first-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_twentyFirstMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 21 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 21 * g ^ t * a ^ (K - t)) =
      g * waitWeightTwentyFirstP a g * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) * waitWeightTwentyFirstQ a g K := by
  induction K with
  | zero =>
      simp [waitWeight, waitWeightTwentyFirstQ]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 21 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 21 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 21 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 21 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 21 * g ^ (K + 1) := by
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
          (a - g) ^ 21 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 21 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 21 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 21 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      have hrec := waitWeightTwentyFirstQ_rec a g K
      have hrecG : g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
          waitWeightTwentyFirstQ a g (K + 1) =
          g ^ (K + 1) * (g * waitWeightTwentyFirstP a g) +
            g ^ (K + 1) * (a * ((K : ℝ) + 1) * waitWeightTwentyFirstQ a g K) -
              g ^ (K + 1) * ((a - g) ^ 21 * ((K : ℝ) + 1) ^ 21) := by
        calc
          g ^ (K + 1) * g * ((K : ℝ) + 1 + 1) *
              waitWeightTwentyFirstQ a g (K + 1) =
              g ^ (K + 1) * (g * ((K : ℝ) + 2) *
                waitWeightTwentyFirstQ a g (K + 1)) := by ring
          _ = g ^ (K + 1) * (g * waitWeightTwentyFirstP a g +
                a * ((K : ℝ) + 1) * waitWeightTwentyFirstQ a g K -
                  (a - g) ^ 21 * ((K : ℝ) + 1) ^ 21) := by rw [hrec]
          _ = _ := by ring
      rw [hrecG]
      ring

set_option maxHeartbeats 512000000 in
/-- On the diagonal `a = g`, the twenty-first moment is the classical sum of
twenty-first powers times `a ^ K`. -/
theorem waitWeight_twentyFirstMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 21 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 1) *
        (30 * (K : ℝ) ^ 18 + 270 * (K : ℝ) ^ 17 + 585 * (K : ℝ) ^ 16 - 1440 * (K : ℝ) ^ 15 - 5020 * (K : ℝ) ^ 14 + 11480 * (K : ℝ) ^ 13 + 35355 * (K : ℝ) ^ 12 - 82190 * (K : ℝ) ^ 11 - 190745 * (K : ℝ) ^ 10 + 463680 * (K : ℝ) ^ 9 + 733035 * (K : ℝ) ^ 8 - 1929750 * (K : ℝ) ^ 7 - 1783781 * (K : ℝ) ^ 6 + 5497312 * (K : ℝ) ^ 5 + 1981107 * (K : ℝ) ^ 4 - 9459526 * (K : ℝ) ^ 3 + 1062932 * (K : ℝ) ^ 2 + 7333662 * (K : ℝ) - 3666831) / 660) *
        a ^ K := by
  have hsum :
      (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 21) =
        ((K : ℝ) * (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 1) *
          (30 * (K : ℝ) ^ 18 + 270 * (K : ℝ) ^ 17 + 585 * (K : ℝ) ^ 16 - 1440 * (K : ℝ) ^ 15 - 5020 * (K : ℝ) ^ 14 + 11480 * (K : ℝ) ^ 13 + 35355 * (K : ℝ) ^ 12 - 82190 * (K : ℝ) ^ 11 - 190745 * (K : ℝ) ^ 10 + 463680 * (K : ℝ) ^ 9 + 733035 * (K : ℝ) ^ 8 - 1929750 * (K : ℝ) ^ 7 - 1783781 * (K : ℝ) ^ 6 + 5497312 * (K : ℝ) ^ 5 + 1981107 * (K : ℝ) ^ 4 - 9459526 * (K : ℝ) ^ 3 + 1062932 * (K : ℝ) ^ 2 + 7333662 * (K : ℝ) - 3666831) / 660) := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 21 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 21 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Twelfth index-weighted binomial generating identities -/

set_option maxHeartbeats 12800000000 in
theorem binomial_twelfth_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 12 + 1),
      (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 *
        (A * x) ^ k * B ^ (K + 12 - k)) =
      ((K : ℝ) + 12) * ((A * x) ^ 1 * (B + A * x) ^ (K + 11) + 2047 * ((K : ℝ) + 11) * (A * x) ^ 2 * (B + A * x) ^ (K + 10) + 86526 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * (A * x) ^ 3 * (B + A * x) ^ (K + 9) + 611501 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * (A * x) ^ 4 * (B + A * x) ^ (K + 8) + 1379400 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * (A * x) ^ 5 * (B + A * x) ^ (K + 7) + 1323652 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * (A * x) ^ 6 * (B + A * x) ^ (K + 6) + 627396 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 7 * (B + A * x) ^ (K + 5) + 159027 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 8 * (B + A * x) ^ (K + 4) + 22275 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 9 * (B + A * x) ^ (K + 3) + 1705 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 10 * (B + A * x) ^ (K + 2) + 66 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 11 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 12 * (B + A * x) ^ (K + 0)) := by
  have h1 := binomial_falling_pow_sum A B x (K + 12) 1 (by omega)
  have h2 := binomial_falling_pow_sum A B x (K + 12) 2 (by omega)
  have h3 := binomial_falling_pow_sum A B x (K + 12) 3 (by omega)
  have h4 := binomial_falling_pow_sum A B x (K + 12) 4 (by omega)
  have h5 := binomial_falling_pow_sum A B x (K + 12) 5 (by omega)
  have h6 := binomial_falling_pow_sum A B x (K + 12) 6 (by omega)
  have h7 := binomial_falling_pow_sum A B x (K + 12) 7 (by omega)
  have h8 := binomial_falling_pow_sum A B x (K + 12) 8 (by omega)
  have h9 := binomial_falling_pow_sum A B x (K + 12) 9 (by omega)
  have h10 := binomial_falling_pow_sum A B x (K + 12) 10 (by omega)
  have h11 := binomial_falling_pow_sum A B x (K + 12) 11 (by omega)
  have h12 := binomial_falling_pow_sum A B x (K + 12) 12 (by omega)
  have e1 : K + 12 - 1 = K + 11 := by omega
  have e2 : K + 12 - 2 = K + 10 := by omega
  have e3 : K + 12 - 3 = K + 9 := by omega
  have e4 : K + 12 - 4 = K + 8 := by omega
  have e5 : K + 12 - 5 = K + 7 := by omega
  have e6 : K + 12 - 6 = K + 6 := by omega
  have e7 : K + 12 - 7 = K + 5 := by omega
  have e8 : K + 12 - 8 = K + 4 := by omega
  have e9 : K + 12 - 9 = K + 3 := by omega
  have e10 : K + 12 - 10 = K + 2 := by omega
  have e11 : K + 12 - 11 = K + 1 := by omega
  have e12 : K + 12 - 12 = K + 0 := by omega
  calc
    (∑ k ∈ Finset.range (K + 12 + 1),
        (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 *
          (A * x) ^ k * B ^ (K + 12 - k)) =
        (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 12 * (A * x) ^ k * B ^ (K + 12 - k)) + 66 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 11 * (A * x) ^ k * B ^ (K + 12 - k)) + 1705 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 10 * (A * x) ^ k * B ^ (K + 12 - k)) + 22275 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 9 * (A * x) ^ k * B ^ (K + 12 - k)) + 159027 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 8 * (A * x) ^ k * B ^ (K + 12 - k)) + 627396 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 7 * (A * x) ^ k * B ^ (K + 12 - k)) + 1323652 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 6 * (A * x) ^ k * B ^ (K + 12 - k)) + 1379400 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 5 * (A * x) ^ k * B ^ (K + 12 - k)) + 611501 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 4 * (A * x) ^ k * B ^ (K + 12 - k)) + 86526 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 3 * (A * x) ^ k * B ^ (K + 12 - k)) + 2047 * (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 2 * (A * x) ^ k * B ^ (K + 12 - k)) + (∑ k ∈ Finset.range (K + 12 + 1), (Nat.choose (K + 12) k : ℝ) * binomialFalling (k : ℝ) 1 * (A * x) ^ k * B ^ (K + 12 - k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [binomialFalling]
      ring
    _ = binomialFalling ((K + 12 : ℕ) : ℝ) 12 * (A * x) ^ 12 * (B + A * x) ^ (K + 12 - 12) + 66 * (binomialFalling ((K + 12 : ℕ) : ℝ) 11 * (A * x) ^ 11 * (B + A * x) ^ (K + 12 - 11)) + 1705 * (binomialFalling ((K + 12 : ℕ) : ℝ) 10 * (A * x) ^ 10 * (B + A * x) ^ (K + 12 - 10)) + 22275 * (binomialFalling ((K + 12 : ℕ) : ℝ) 9 * (A * x) ^ 9 * (B + A * x) ^ (K + 12 - 9)) + 159027 * (binomialFalling ((K + 12 : ℕ) : ℝ) 8 * (A * x) ^ 8 * (B + A * x) ^ (K + 12 - 8)) + 627396 * (binomialFalling ((K + 12 : ℕ) : ℝ) 7 * (A * x) ^ 7 * (B + A * x) ^ (K + 12 - 7)) + 1323652 * (binomialFalling ((K + 12 : ℕ) : ℝ) 6 * (A * x) ^ 6 * (B + A * x) ^ (K + 12 - 6)) + 1379400 * (binomialFalling ((K + 12 : ℕ) : ℝ) 5 * (A * x) ^ 5 * (B + A * x) ^ (K + 12 - 5)) + 611501 * (binomialFalling ((K + 12 : ℕ) : ℝ) 4 * (A * x) ^ 4 * (B + A * x) ^ (K + 12 - 4)) + 86526 * (binomialFalling ((K + 12 : ℕ) : ℝ) 3 * (A * x) ^ 3 * (B + A * x) ^ (K + 12 - 3)) + 2047 * (binomialFalling ((K + 12 : ℕ) : ℝ) 2 * (A * x) ^ 2 * (B + A * x) ^ (K + 12 - 2)) + binomialFalling ((K + 12 : ℕ) : ℝ) 1 * (A * x) ^ 1 * (B + A * x) ^ (K + 12 - 1) := by
      rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    _ = _ := by
      simp only [binomialFalling]
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
      push_cast
      ring

/-- Explicit closed form for the twelfth index-weighted geometric binomial sum,
including the extra shifted power on both rates. -/
noncomputable def waitWeightTwelfthBinomialClosedForm (A B x : ℝ) (K : ℕ) : ℝ :=
  A * B * (((K : ℝ) + 12) * ((A * x) ^ 1 * (B + A * x) ^ (K + 11) + 2047 * ((K : ℝ) + 11) * (A * x) ^ 2 * (B + A * x) ^ (K + 10) + 86526 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * (A * x) ^ 3 * (B + A * x) ^ (K + 9) + 611501 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * (A * x) ^ 4 * (B + A * x) ^ (K + 8) + 1379400 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * (A * x) ^ 5 * (B + A * x) ^ (K + 7) + 1323652 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * (A * x) ^ 6 * (B + A * x) ^ (K + 6) + 627396 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * (A * x) ^ 7 * (B + A * x) ^ (K + 5) + 159027 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * (A * x) ^ 8 * (B + A * x) ^ (K + 4) + 22275 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * (A * x) ^ 9 * (B + A * x) ^ (K + 3) + 1705 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * (A * x) ^ 10 * (B + A * x) ^ (K + 2) + 66 * ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * (A * x) ^ 11 * (B + A * x) ^ (K + 1) + ((K : ℝ) + 11) * ((K : ℝ) + 10) * ((K : ℝ) + 9) * ((K : ℝ) + 8) * ((K : ℝ) + 7) * ((K : ℝ) + 6) * ((K : ℝ) + 5) * ((K : ℝ) + 4) * ((K : ℝ) + 3) * ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 12 * (B + A * x) ^ (K + 0)))

/-- Twelfth index-weighted binomial sum with an extra shifted power on both rates. -/
theorem binomial_twelfth_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 12 + 1),
      (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
        A ^ (k + 1) * B ^ (K + 12 - k + 1)) =
      waitWeightTwelfthBinomialClosedForm A B x K := by
  have hfac : ∀ k ∈ Finset.range (K + 12 + 1),
      (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
          A ^ (k + 1) * B ^ (K + 12 - k + 1) =
        A * B * ((Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 *
          (A * x) ^ k * B ^ (K + 12 - k)) := by
    intro k hk
    have hk' : k ≤ K + 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 12 - k + 1 = (K + 12 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 12 - k), mul_pow A x k]
    ring
  calc
    (∑ k ∈ Finset.range (K + 12 + 1),
        (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
          A ^ (k + 1) * B ^ (K + 12 - k + 1)) =
        ∑ k ∈ Finset.range (K + 12 + 1),
          A * B * ((Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 *
            (A * x) ^ k * B ^ (K + 12 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 12 + 1),
          ((Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 *
            (A * x) ^ k * B ^ (K + 12 - k)) := by
      rw [Finset.mul_sum]
    _ = waitWeightTwelfthBinomialClosedForm A B x K := by
      rw [waitWeightTwelfthBinomialClosedForm, binomial_twelfth_pow_sum]

/-- All-order twelfth index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_twelfth_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 12 + 1),
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
            waitWeight a g k) =
      waitWeightTwelfthBinomialClosedForm a 1 x K -
        waitWeightTwelfthBinomialClosedForm g 1 x K := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 12 + 1),
            (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 12 + 1),
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 12 + 1),
      (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_twelfth_mul_pow_sum a 1 x K
  have hg := binomial_twelfth_mul_pow_sum g 1 x K
  simp only [one_pow, mul_one] at ha hg
  rw [ha, hg]

/-- Value of the twelfth index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_twelfth_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 12 + 1),
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 *
            waitWeight a g k) =
      waitWeightTwelfthBinomialClosedForm a 1 1 K -
        waitWeightTwelfthBinomialClosedForm g 1 1 K := by
  have h := waitWeight_binomial_twelfth_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order twelfth index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_twelfth_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 12 + 1),
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 12 - k)) =
      waitWeightTwelfthBinomialClosedForm a b x K -
        waitWeightTwelfthBinomialClosedForm a h x K -
        waitWeightTwelfthBinomialClosedForm g b x K +
        waitWeightTwelfthBinomialClosedForm g h x K := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 12 + 1),
            (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 12 - k)) =
        ∑ k ∈ Finset.range (K + 12 + 1),
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 12 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 12 + 1),
      (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 12 - k)) =
        (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
            a ^ (k + 1) * b ^ (K + 12 - k + 1) -
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
            a ^ (k + 1) * h ^ (K + 12 - k + 1) -
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
            g ^ (k + 1) * b ^ (K + 12 - k + 1) +
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 * x ^ k *
            g ^ (k + 1) * h ^ (K + 12 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 12 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_twelfth_mul_pow_sum a b x K,
    binomial_twelfth_mul_pow_sum a h x K,
    binomial_twelfth_mul_pow_sum g b x K,
    binomial_twelfth_mul_pow_sum g h x K]

/-- Value of the twelfth index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_twelfth_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 12 + 1),
          (Nat.choose (K + 12) k : ℝ) * (k : ℝ) ^ 12 *
            waitWeight a g k * waitWeight b h (K + 12 - k)) =
      waitWeightTwelfthBinomialClosedForm a b 1 K -
        waitWeightTwelfthBinomialClosedForm a h 1 K -
        waitWeightTwelfthBinomialClosedForm g b 1 K +
        waitWeightTwelfthBinomialClosedForm g h 1 K := by
  have h := waitWeight_binomial_cross_twelfth_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightTwentyFirstMomentAndTwelfthBinomialIndexMoments
