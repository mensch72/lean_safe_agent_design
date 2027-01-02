import Trial.Rules.RoughCapFourLedgerWalkThirtyNine1007089205076601796945747386344239061

/-!
# Scale Forty for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591) / sqrt n`.

This convergent has partial quotient `1` from the Thirty-Nine and Thirty-Eight
convergents.  The exact integer certificates are
`p = 1 * p(Thirty-Nine) + p(Thirty-Eight)`,
`q = 1 * q(Thirty-Nine) + q(Thirty-Eight)` and determinant `-1`.
The derivative of the leading polynomial is positive at the new (lower) scale,
which is the `k = 1` intermediate fraction between the Thirty-Eight and
Thirty-Nine scales, while it is negative at the `k = 2` intermediate fraction
`2330945531777774160961775742391458676 / 2128024041885311230480309458287259061` and at the Thirty-Nine scale.  Thus the unique positive
critical point lies strictly between the `k = 1` and `k = 2` intermediate
fractions, confirming that the next partial quotient is exactly `1` (not
assumed from an approximate expansion).  All determinant, derivative-sign,
and strict-improvement certificates in this file are exact rational calculations.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-Nine walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale1323856326701172364016028356047219615

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 1323856326701172364016028356047219615 / 1208607431111201824311177754137029591

/-- The `k = 2` intermediate fraction between the Thirty-Nine and Thirty-Eight
convergents, used to certify that the next partial quotient is exactly `1`. -/
noncomputable def k2Scale : ℝ := 2330945531777774160961775742391458676 / 2128024041885311230480309458287259061

/-- The leading coefficient at scale
`a = (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (12094432285604222361347116494345847620627770971604252533081326597574848605969714372980583545921943449797720254440923037017483510774876535059521150715868019514019964616901784801268274551936006304771172161019810911406619847041138535794291064832702781805232793 / 19287093337853261717533646391718982248729119665745326215285253364754176320797469644974508637103508335854681903349946082216056081937816301268517791026426591511463808444299762172575576469312593115536483790781653510571781768147866881222093760271964058379422720 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (12094432285604222361347116494345847620627770971604252533081326597574848605969714372980583545921943449797720254440923037017483510774876535059521150715868019514019964616901784801268274551936006304771172161019810911406619847041138535794291064832702781805232793 / 77148373351413046870134585566875928994916478662981304861141013459016705283189878579898034548414033343418727613399784328864224327751265205074071164105706366045855233777199048690302305877250372462145935163126614042287127072591467524888375041087856233517690880 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (254972078792022018946514922962660847073916226964960643652657611358474602566783313353583904536390674148506493951891541982113041941400305355472672885671437990731101333594193207876629630084290172001079919661751130731619922241191144980291315522541495026203705 / 964354666892663085876682319585949112436455983287266310764262668237708816039873482248725431855175416792734095167497304110802804096890815063425889551321329575573190422214988108628778823465629655776824189539082675528589088407393344061104688013598202918971136 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-534416656954648106520039191658122137337556241462584447818259782210764643628745243346490958181006087656090410518373188078407290234916441000457369463581182555235194833140328938415610522413515327115102044077976882172896753621770102777678249148884638919168125 / 964354666892663085876682319585949112436455983287266310764262668237708816039873482248725431855175416792734095167497304110802804096890815063425889551321329575573190422214988108628778823465629655776824189539082675528589088407393344061104688013598202918971136 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (121153205204655021682108251286356913476389273627686781807751280310049012443847842976060431419765905527625986731701582441576177469963604871304992039826950027027362236363381796969590304143427175621930341604410158500696912426734485631691410268151708398359375 / 241088666723165771469170579896487278109113995821816577691065667059427204009968370562181357963793854198183523791874326027700701024222703765856472387830332393893297605553747027157194705866407413944206047384770668882147272101848336015276172003399550729742784 : ℝ)

lemma scale_eq : scale = (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) := rfl

lemma k2Scale_eq : k2Scale = (2330945531777774160961775742391458676 / 2128024041885311230480309458287259061 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (12094432285604222361347116494345847620627770971604252533081326597574848605969714372980583545921943449797720254440923037017483510774876535059521150715868019514019964616901784801268274551936006304771172161019810911406619847041138535794291064832702781805232793 / 19287093337853261717533646391718982248729119665745326215285253364754176320797469644974508637103508335854681903349946082216056081937816301268517791026426591511463808444299762172575576469312593115536483790781653510571781768147866881222093760271964058379422720 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  norm_num

lemma correctionA_eq_poly : correctionA =
    (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
      (105 / 256 : ℝ) * scale ^ 7 := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq_poly : correctionB =
    (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7 := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq_poly : correctionC = (17 / 64 : ℝ) * scale ^ 7 := by
  rw [correctionC, scale_eq]
  norm_num

/-- The registered walk constant equals the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The derivative of the leading polynomial. -/
noncomputable def leadingDerivative (s : ℝ) : ℝ :=
  (24 / 25 : ℝ) - (333 / 200 : ℝ) * s ^ 2 + (405 / 256 : ℝ) * s ^ 4 -
    (735 / 1024 : ℝ) * s ^ 6

/-- The leading polynomial is increasing at the new (lower)
continued-fraction scale. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous (Thirty-Nine)
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is also decreasing at the `k = 2` intermediate
fraction, so the critical point lies below that fraction. -/
lemma leadingDerivative_k2_neg :
    leadingDerivative k2Scale < 0 := by
  rw [leadingDerivative, k2Scale_eq]
  norm_num

/-- The derivative is positive at the new scale and negative at the previous
scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ∧
      leadingDerivative (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the Thirty-Nine scale, so the two
derivative signs bracket the critical point in increasing order. -/
lemma scale_lt_prev_scale :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) := by
  norm_num

/-- The new scale is the `k = 1` intermediate fraction and `k2Scale` is the
`k = 2` intermediate fraction; the critical point is bracketed below `k2Scale`
and `k2Scale` lies strictly between the new scale and the previous scale. -/
lemma new_lt_k2_lt_prev :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) < k2Scale ∧
      k2Scale < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) := by
  constructor
  · rw [k2Scale_eq]; norm_num
  · rw [k2Scale_eq]; norm_num

lemma k2_derivative_bracket :
    0 < leadingDerivative (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ∧
      leadingDerivative k2Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k2_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Thirty-Nine and Thirty-Eight convergents. -/
lemma scale_recurrence_num :
    (1323856326701172364016028356047219615 : ℤ) = 1 * 1007089205076601796945747386344239061 + 316767121624570567070280969702980554 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Thirty-Nine and Thirty-Eight convergents. -/
lemma scale_recurrence_den :
    (1208607431111201824311177754137029591 : ℤ) = 1 * 919416610774109406169131704150229470 + 289190820337092418142046049986800121 := by
  norm_num

/-- The new and Thirty-Nine continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (1323856326701172364016028356047219615 : ℤ) * 919416610774109406169131704150229470 - 1007089205076601796945747386344239061 * 1208607431111201824311177754137029591 = -1 := by
  norm_num

/-- The new and Thirty-Eight continued-fraction scales have determinant `1`. -/
lemma scale_determinant_thirtyEight :
    (1323856326701172364016028356047219615 : ℤ) * 289190820337092418142046049986800121 - 316767121624570567070280969702980554 * 1208607431111201824311177754137029591 = 1 := by
  norm_num

/-- The `k = 2` intermediate fraction is the sum of the new and Thirty-Nine
convergents. -/
lemma k2_num_eq :
    (2330945531777774160961775742391458676 : ℤ) = 1323856326701172364016028356047219615 + 1007089205076601796945747386344239061 := by
  norm_num

lemma k2_den_eq :
    (2128024041885311230480309458287259061 : ℤ) = 1208607431111201824311177754137029591 + 919416610774109406169131704150229470 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (1323856326701172364016028356047219615 : ℤ) = 1 * 1007089205076601796945747386344239061 + 316767121624570567070280969702980554 ∧
      (1208607431111201824311177754137029591 : ℤ) = 1 * 919416610774109406169131704150229470 + 289190820337092418142046049986800121 ∧
      (1323856326701172364016028356047219615 : ℤ) * 919416610774109406169131704150229470 - 1007089205076601796945747386344239061 * 1208607431111201824311177754137029591 = -1 ∧
      0 < leadingDerivative (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ∧
      leadingDerivative k2Scale < 0 ∧
      (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) < k2Scale ∧
      k2Scale < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_pos, leadingDerivative_k2_neg,
    new_lt_k2_lt_prev.1, new_lt_k2_lt_prev.2⟩

/-- The derivative polynomial viewed as a polynomial in `s ^ 2`. -/
noncomputable def leadingDerivativeSq (y : ℝ) : ℝ :=
  (24 / 25 : ℝ) - (333 / 200 : ℝ) * y + (405 / 256 : ℝ) * y ^ 2 -
    (735 / 1024 : ℝ) * y ^ 3

lemma leadingDerivative_eq_sq (s : ℝ) :
    leadingDerivative s = leadingDerivativeSq (s ^ 2) := by
  unfold leadingDerivative leadingDerivativeSq
  ring

/-- `leadingDerivativeSq` is strictly decreasing on all of `ℝ`. -/
lemma leadingDerivativeSq_strictAnti {y₁ y₂ : ℝ} (h : y₁ < y₂) :
    leadingDerivativeSq y₂ < leadingDerivativeSq y₁ := by
  have hdiff : leadingDerivativeSq y₁ - leadingDerivativeSq y₂ =
      (y₂ - y₁) * ((333 / 200 : ℝ) - (405 / 256 : ℝ) * (y₁ + y₂) +
        (735 / 1024 : ℝ) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)) := by
    unfold leadingDerivativeSq
    ring
  have hB : 0 < (333 / 200 : ℝ) - (405 / 256 : ℝ) * (y₁ + y₂) +
        (735 / 1024 : ℝ) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) := by
    have hrepr : (333 / 200 : ℝ) - (405 / 256 : ℝ) * (y₁ + y₂) +
        (735 / 1024 : ℝ) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) =
        (39411 / 78400 : ℝ) + (2205 / 4096 : ℝ) * (y₁ + y₂ - 72 / 49) ^ 2 +
          (735 / 4096 : ℝ) * (y₁ - y₂) ^ 2 := by
      ring
    rw [hrepr]
    positivity
  have hyx : 0 < y₂ - y₁ := sub_pos.mpr h
  have hpos : 0 < leadingDerivativeSq y₁ - leadingDerivativeSq y₂ := by
    rw [hdiff]
    exact mul_pos hyx hB
  linarith

/-- The leading derivative is positive at every scale with `s²` at most the
new scale squared. -/
lemma leadingDerivative_pos_of_new_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous (Thirty-Nine) scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the new (lower) and Thirty-Nine (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_prev_sq_le hle'
    linarith

/-- The leading derivative is negative at every scale with `s²` at least the
`k = 2` intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k2_sq_le {s : ℝ}
    (hs : k2Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k2Scale ^ 2 < s ^ 2
  · have hk2Sq : leadingDerivativeSq (k2Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k2_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk2Sq
  · have heq : s ^ 2 = k2Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k2_neg

/-- Every critical point of the leading polynomial has its square between the
new `k = 1` intermediate fraction and the `k = 2` intermediate fraction. -/
theorem critical_sq_bracket_k2 {s : ℝ} (hroot : leadingDerivative s = 0) :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < k2Scale ^ 2 := by
  constructor
  · exact (critical_sq_bracket hroot).1
  · by_contra hle
    have hle' : k2Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k2_sq_le hle'
    linarith

/-- The positive critical point of the leading polynomial is unique. -/
theorem leadingDerivative_eq_zero_unique {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hsroot : leadingDerivative s = 0) (htroot : leadingDerivative t = 0) : s = t := by
  have hsroot' : leadingDerivativeSq (s ^ 2) = 0 := by
    rw [← leadingDerivative_eq_sq]
    exact hsroot
  have htroot' : leadingDerivativeSq (t ^ 2) = 0 := by
    rw [← leadingDerivative_eq_sq]
    exact htroot
  have hsq : s ^ 2 = t ^ 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := leadingDerivativeSq_strictAnti hlt
      rw [htroot', hsroot'] at h
      linarith
    · have h := leadingDerivativeSq_strictAnti hgt
      rw [hsroot', htroot'] at h
      linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · linarith

/-- The finite-horizon correction is nonnegative.  In terms of `n - 2`, its
numerator is `A * (n-2)² + (4*A+B) * (n-2) + (4*A+2*B+C)`, and all three
coefficients are nonnegative. -/
lemma correction_numerator_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ correctionA * (n : ℝ) ^ 2 + correctionB * (n : ℝ) + correctionC := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn20 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hn2
  have hA : 0 ≤ correctionA := by
    rw [correctionA]
    norm_num
  have hlin : 0 ≤ 4 * correctionA + correctionB := by
    rw [correctionA, correctionB]
    norm_num
  have hconst : 0 ≤ 4 * correctionA + 2 * correctionB + correctionC := by
    rw [correctionA, correctionB, correctionC]
    norm_num
  have hquad : 0 ≤ correctionA * ((n : ℝ) - 2) ^ 2 :=
    mul_nonneg hA (sq_nonneg _)
  have hlinear : 0 ≤ (4 * correctionA + correctionB) * ((n : ℝ) - 2) :=
    mul_nonneg hlin hn20
  nlinarith

/-- The rescaled eighth-moment minorant gives the leading-coefficient
bound at every horizon at least two. -/
theorem walkConstant_mul_sqrt_le_walk_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    walkConstant * Real.sqrt n ≤ walk n 0 := by
  set r := Real.sqrt (n : ℝ) with hrdef
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := Real.sqrt_pos.2 hnpos
  have hr2 : r ^ 2 = (n : ℝ) := by
    rw [hrdef, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hs : 0 < scale := by rw [scale_eq]; norm_num
  have h := momentPoly_le_walk (a := scale / r) (div_pos hs hr) n 0
  have heq : momentPoly (scale / r) n 0 =
      walkConstant * r + correctionA / r + correctionB / r ^ 3 + correctionC / r ^ 5 := by
    simp only [momentPoly, moment_one, moment_two, moment_three, moment_four]
    rw [walkConstant_eq_leadingPolynomial, correctionA_eq_poly,
      correctionB_eq_poly, correctionC_eq_poly]
    rw [← hr2]
    field_simp [hr.ne']
    ring
  rw [heq] at h
  have hP := correction_numerator_nonneg hn
  have hfrac : 0 ≤
      (correctionA * (n : ℝ) ^ 2 + correctionB * (n : ℝ) + correctionC) / r ^ 5 :=
    div_nonneg hP (by positivity)
  have hid :
      walkConstant * r + correctionA / r + correctionB / r ^ 3 + correctionC / r ^ 5 -
        walkConstant * r =
      (correctionA * (n : ℝ) ^ 2 + correctionB * (n : ℝ) + correctionC) / r ^ 5 := by
    rw [← hr2]
    field_simp [hr.ne']
    ring
  have hdiff : 0 ≤
      walkConstant * r + correctionA / r + correctionB / r ^ 3 + correctionC / r ^ 5 -
        walkConstant * r := by
    rw [hid]
    exact hfrac
  rw [hrdef]
  linarith

/-- The rescaled eighth-moment bound at every horizon. -/
theorem walkConstant_mul_sqrt_le_walk (n : ℕ) :
    walkConstant * Real.sqrt n ≤ walk n 0 := by
  by_cases h0 : n = 0
  · subst n
    simp [walk]
  by_cases h1 : n = 1
  · subst n
    norm_num [walk, walkConstant_eq]
  exact walkConstant_mul_sqrt_le_walk_of_two_le (by omega)

/-- The new convergent strictly improves the previous
`1007089205076601796945747386344239061 / 919416610774109406169131704150229470` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1007089205076601796945747386344239061.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1007089205076601796945747386344239061.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale1007089205076601796945747386344239061.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Thirty-Nine walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale1007089205076601796945747386344239061.walkConstant < walkConstant :=
  ⟨scale_lt_prev_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`1007089205076601796945747386344239061 / 919416610774109406169131704150229470` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1007089205076601796945747386344239061.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1007089205076601796945747386344239061.policyConstant_eq,
      policyConstant_eq]
  have h := prev_walkConstant_lt_walkConstant
  linarith

/-- **A further improved explicit two-person lower bound for every no-lot rule.**
For every policy and every horizon, some valid play of exactly `n` choices
leaves one person short by at least `policyConstant * G * sqrt n`. -/
theorem two_person_no_lot_lower_bound_walkConstant {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - policyConstant * G * Real.sqrt n := by
  obtain ⟨l, hl, hlen, j, hj⟩ := owed_play hG w n [] (by simp)
  refine ⟨l, hl, by simpa using hlen, j, ?_⟩
  have howed : owed G w n [] = G / 4 * walk n 0 := by simp [owed, due, got]
  rw [howed] at hj
  have hwalk := mul_le_mul_of_nonneg_left (walkConstant_mul_sqrt_le_walk n)
    (show 0 ≤ G / 4 by positivity)
  have heq : policyConstant * G * Real.sqrt n =
      (G / 4) * (walkConstant * Real.sqrt n) := by
    rw [policyConstant_eq]
    ring
  rw [heq]
  exact hj.trans (sub_le_sub_left hwalk _)

/-- The walk bound with its rational constant written literally. -/
theorem walk_bound_explicit (n : ℕ) :
    (12094432285604222361347116494345847620627770971604252533081326597574848605969714372980583545921943449797720254440923037017483510774876535059521150715868019514019964616901784801268274551936006304771172161019810911406619847041138535794291064832702781805232793 / 19287093337853261717533646391718982248729119665745326215285253364754176320797469644974508637103508335854681903349946082216056081937816301268517791026426591511463808444299762172575576469312593115536483790781653510571781768147866881222093760271964058379422720 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (12094432285604222361347116494345847620627770971604252533081326597574848605969714372980583545921943449797720254440923037017483510774876535059521150715868019514019964616901784801268274551936006304771172161019810911406619847041138535794291064832702781805232793 / 77148373351413046870134585566875928994916478662981304861141013459016705283189878579898034548414033343418727613399784328864224327751265205074071164105706366045855233777199048690302305877250372462145935163126614042287127072591467524888375041087856233517690880 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (12094432285604222361347116494345847620627770971604252533081326597574848605969714372980583545921943449797720254440923037017483510774876535059521150715868019514019964616901784801268274551936006304771172161019810911406619847041138535794291064832702781805232793 / 77148373351413046870134585566875928994916478662981304861141013459016705283189878579898034548414033343418727613399784328864224327751265205074071164105706366045855233777199048690302305877250372462145935163126614042287127072591467524888375041087856233517690880 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale1323856326701172364016028356047219615
