import Trial.Rules.RoughCapFourLedgerWalkThirtyFour8868001017350081056612689817689719

/-!
# Scale Thirty-Five for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (23959919592770007339145893708803840 / 21874078239900492315915275152174521) / sqrt n`.

This convergent has partial quotient `2` from the Thirty-Four and Thirty-Three
convergents: `p = 2 * p(Thirty-Four) + p(Thirty-Three)` and similarly for `q`.
Its determinant with Thirty-Four is `+1` (and with Thirty-Three is `-2`).  The
derivative of the leading polynomial is negative at the new (upper) scale and
positive at Thirty-Four and at the next intermediate fraction
`32827920610120088395758583526493559 / 29970071522931659427078279037654586`, which is the sum of the new and Thirty-Four scales.
The unique positive critical point lies strictly between that intermediate
fraction and the new scale, confirming that the partial quotient is exactly `2`
(not assumed from an approximate expansion).

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-Four walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale23959919592770007339145893708803840

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 23959919592770007339145893708803840 / 21874078239900492315915275152174521

/-- The next intermediate fraction toward the Thirty-Four convergent, used to
certify that the partial quotient is exactly `2`. -/
noncomputable def k3Scale : ℝ := 32827920610120088395758583526493559 / 29970071522931659427078279037654586

/-- The leading coefficient at scale
`a = (23959919592770007339145893708803840 / 21874078239900492315915275152174521) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (2504239047322488116435624163688180262922054063084685324452158085767610997407204055453898482630027611986860139150241312663086957628428520259569488373325415919746146459568859441175942395835780219573145506770874795106108661136576910144231348224 / 3993531164211448451732538264150220473440715610494229992139498399756345037954513543150735476357671317100262956434398870121562514114986292131121187875671656423007018374464089464808559038871289106894285935059106615918709522877598524527028566735 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (626059761830622029108906040922045065730513515771171331113039521441902749351801013863474620657506902996715034787560328165771739407107130064892372093331353979936536614892214860293985598958945054893286376692718698776527165284144227536057837056 / 3993531164211448451732538264150220473440715610494229992139498399756345037954513543150735476357671317100262956434398870121562514114986292131121187875671656423007018374464089464808559038871289106894285935059106615918709522877598524527028566735 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (211175198838551652790673200883911343781847655734217030719638527741480959326891149454349562178901006838865410271527679145420810717360254945243018857897924757655712281521708297683710502470761277115315707736811360010694428240978071229258792960 / 798706232842289690346507652830044094688143122098845998427899679951269007590902708630147095271534263420052591286879774024312502822997258426224237575134331284601403674892817892961711807774257821378857187011821323183741904575519704905405713347 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-442619224542962269130594564603573245116123527326124592870613789443071593540808796142595096117926370632360449181897971885842427596956349779472694820267683274872440468329431037258351551108053754657765478529040384157102930529898056048967680000 / 798706232842289690346507652830044094688143122098845998427899679951269007590902708630147095271534263420052591286879774024312502822997258426224237575134331284601403674892817892961711807774257821378857187011821323183741904575519704905405713347 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (1204110771041244203895313336705953681182190811993710012361812024410644860580271691974447904344509488570537837656659674868626410917045901417504047884807999587815014443736091704771679011446026147661327504039337682865198390698173603512320000000 / 2396118698526869071039522958490132284064429366296537995283699039853807022772708125890441285814602790260157773860639322072937508468991775278672712725402993853804211024678453678885135423322773464136571561035463969551225713726559114716217140041 : ℝ)

lemma scale_eq : scale = (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) := rfl

lemma k3Scale_eq : k3Scale = (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (2504239047322488116435624163688180262922054063084685324452158085767610997407204055453898482630027611986860139150241312663086957628428520259569488373325415919746146459568859441175942395835780219573145506770874795106108661136576910144231348224 / 3993531164211448451732538264150220473440715610494229992139498399756345037954513543150735476357671317100262956434398870121562514114986292131121187875671656423007018374464089464808559038871289106894285935059106615918709522877598524527028566735 : ℝ) := rfl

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

/-- The leading polynomial is decreasing at the new (upper)
continued-fraction scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Thirty-Four)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is positive at the next intermediate fraction, so
the critical point lies above that fraction. -/
lemma leadingDerivative_k3_pos :
    0 < leadingDerivative k3Scale := by
  rw [leadingDerivative, k3Scale_eq]
  norm_num

/-- The derivative is negative at the new scale and positive at the previous
(Thirty-Four) scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) < 0 ∧
      0 < leadingDerivative (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) :=
  ⟨leadingDerivative_new_neg, leadingDerivative_prev_pos⟩

/-- The new scale is strictly greater than the previous (Thirty-Four) scale. -/
lemma new_scale_gt_prev :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) := by
  norm_num

/-- The intermediate fraction lies strictly between the previous (Thirty-Four)
scale and the new scale. -/
lemma prev_lt_k3_lt_new :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) < k3Scale ∧
      k3Scale < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) := by
  constructor
  · rw [k3Scale_eq]; norm_num
  · rw [k3Scale_eq]; norm_num

lemma k3_derivative_bracket :
    leadingDerivative (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) < 0 ∧
      0 < leadingDerivative k3Scale :=
  ⟨leadingDerivative_new_neg, leadingDerivative_k3_pos⟩

/-- The new numerator is the next continued-fraction step (partial quotient 2)
from the Thirty-Four and Thirty-Three convergents. -/
lemma scale_recurrence_num :
    (23959919592770007339145893708803840 : ℤ) = 2 * 8868001017350081056612689817689719 + 6223917558069845225920514073424402 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 2)
from the Thirty-Four and Thirty-Three convergents. -/
lemma scale_recurrence_den :
    (21874078239900492315915275152174521 : ℤ) = 2 * 8095993283031167111163003885480065 + 5682091673838158093589267381214391 := by
  norm_num

/-- The new and Thirty-Four continued-fraction scales have determinant `+1`. -/
lemma scale_determinant :
    (23959919592770007339145893708803840 : ℤ) * 8095993283031167111163003885480065 - 8868001017350081056612689817689719 * 21874078239900492315915275152174521 = 1 := by
  norm_num

/-- The new and Thirty-Three continued-fraction scales have determinant `-2`. -/
lemma scale_determinant_thirtyThree :
    (23959919592770007339145893708803840 : ℤ) * 5682091673838158093589267381214391 - 6223917558069845225920514073424402 * 21874078239900492315915275152174521 = -2 := by
  norm_num

/-- The next intermediate fraction is the sum of the new and Thirty-Four
convergents. -/
lemma k3_num_eq :
    (32827920610120088395758583526493559 : ℤ) = 23959919592770007339145893708803840 + 8868001017350081056612689817689719 := by
  norm_num

lemma k3_den_eq :
    (29970071522931659427078279037654586 : ℤ) = 21874078239900492315915275152174521 + 8095993283031167111163003885480065 := by
  norm_num

/-- Combined exact certificate for the partial quotient `2`: recurrence,
determinants, and strict derivative brackets. -/
theorem partial_quotient_two_certificate :
    (23959919592770007339145893708803840 : ℤ) = 2 * 8868001017350081056612689817689719 + 6223917558069845225920514073424402 ∧
      (21874078239900492315915275152174521 : ℤ) = 2 * 8095993283031167111163003885480065 + 5682091673838158093589267381214391 ∧
      (23959919592770007339145893708803840 : ℤ) * 8095993283031167111163003885480065 - 8868001017350081056612689817689719 * 21874078239900492315915275152174521 = 1 ∧
      (23959919592770007339145893708803840 : ℤ) * 5682091673838158093589267381214391 - 6223917558069845225920514073424402 * 21874078239900492315915275152174521 = -2 ∧
      leadingDerivative (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) < 0 ∧
      0 < leadingDerivative k3Scale ∧
      (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) < k3Scale ∧
      k3Scale < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    scale_determinant_thirtyThree, leadingDerivative_new_neg,
    leadingDerivative_k3_pos, prev_lt_k3_lt_new.1, prev_lt_k3_lt_new.2⟩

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

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
next intermediate fraction squared. -/
lemma leadingDerivative_pos_of_k3_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ k3Scale ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < k3Scale ^ 2
  · have hk3Sq : 0 < leadingDerivativeSq (k3Scale ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k3_pos
    exact hk3Sq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = k3Scale ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k3_pos

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Thirty-Four) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every critical point of the leading polynomial has its square in the bracket
between the next intermediate fraction and the new scale. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    k3Scale ^ 2 < s ^ 2 ∧ s ^ 2 < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k3Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k3_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
    linarith

/-- Every critical point of the leading polynomial also has its square strictly
between the previous (Thirty-Four) scale and the new scale. -/
theorem critical_sq_bracket_prev {s : ℝ} (hroot : leadingDerivative s = 0) :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 := by
  constructor
  · have hk3 := (critical_sq_bracket hroot).1
    have h34k3 : (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2 < k3Scale ^ 2 := by
      rw [k3Scale_eq]
      norm_num
    linarith
  · exact (critical_sq_bracket hroot).2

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
`8868001017350081056612689817689719 / 8095993283031167111163003885480065` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale8868001017350081056612689817689719.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale8868001017350081056612689817689719.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale8868001017350081056612689817689719.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `2`, and the new
scale strictly improves the Thirty-Four walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale8868001017350081056612689817689719.walkConstant < walkConstant :=
  ⟨new_scale_gt_prev, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`8868001017350081056612689817689719 / 8095993283031167111163003885480065` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale8868001017350081056612689817689719.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale8868001017350081056612689817689719.policyConstant_eq,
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
    (2504239047322488116435624163688180262922054063084685324452158085767610997407204055453898482630027611986860139150241312663086957628428520259569488373325415919746146459568859441175942395835780219573145506770874795106108661136576910144231348224 / 3993531164211448451732538264150220473440715610494229992139498399756345037954513543150735476357671317100262956434398870121562514114986292131121187875671656423007018374464089464808559038871289106894285935059106615918709522877598524527028566735 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (626059761830622029108906040922045065730513515771171331113039521441902749351801013863474620657506902996715034787560328165771739407107130064892372093331353979936536614892214860293985598958945054893286376692718698776527165284144227536057837056 / 3993531164211448451732538264150220473440715610494229992139498399756345037954513543150735476357671317100262956434398870121562514114986292131121187875671656423007018374464089464808559038871289106894285935059106615918709522877598524527028566735 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < (626059761830622029108906040922045065730513515771171331113039521441902749351801013863474620657506902996715034787560328165771739407107130064892372093331353979936536614892214860293985598958945054893286376692718698776527165284144227536057837056 / 3993531164211448451732538264150220473440715610494229992139498399756345037954513543150735476357671317100262956434398870121562514114986292131121187875671656423007018374464089464808559038871289106894285935059106615918709522877598524527028566735 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale23959919592770007339145893708803840
