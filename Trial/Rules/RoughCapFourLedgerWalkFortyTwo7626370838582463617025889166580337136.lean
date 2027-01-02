import Trial.Rules.RoughCapFourLedgerWalkFortyOne6302514511881291253009860810533117521

/-!
# Scale Forty-Two for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425) / sqrt n`.

This convergent has partial quotient `1` from the Forty-One and Forty
convergents. The exact integer certificates are
`p = 1 * p(Forty-One) + p(Forty)`,
`q = 1 * q(Forty-One) + q(Forty)` and determinant `-1`.
The derivative of the leading polynomial is positive at the new (lower) scale,
which is the `k = 1` intermediate fraction between the Forty and Forty-One
scales, while it is negative at the `k = 2` intermediate fraction
`13928885350463754870035749977113454657 / 12716300101549035231138863195533725259` and at the Forty-One scale. Thus the unique positive
critical point lies strictly between the `k = 1` and `k = 2` intermediate
fractions, confirming that the next partial quotient is exactly `1` (not
assumed from an approximate expansion). All determinant, derivative-sign,
and strict-improvement certificates in this file are exact rational
calculations.

The scale itself is strictly below the Forty-One scale, as expected for this
convergent, but the leading coefficient strictly improves the Forty-One walk
constant. The finite-horizon correction is a nonnegative quadratic for every
`n ≥ 2`. This is an explicit rational no-lot two-person lower bound, not a
claim about the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale7626370838582463617025889166580337136

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 7626370838582463617025889166580337136 / 6962453766330118527725020474835377425

/-- The `k = 2` intermediate fraction between the Forty-One and Forty
convergents, used to certify that the next partial quotient is exactly `1`. -/
noncomputable def k2Scale : ℝ := 13928885350463754870035749977113454657 / 12716300101549035231138863195533725259

/-- The leading coefficient at scale
`a = (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (4736588716648936988515345445240413477706393787981897317856777637812172347189118348727347448234901752210850935560605001244173526047255685321324789985549945870237091807938821287880588338808381549020108714964882426145100699778847521331040102722900722918509696 / 7553478040450797649404571065430173392259685840705982743173554180633730757765714455435317482318204971863514573069938813428395954281566756084860910936724978425848282650942174624157300290162907002368033340054912526119842094786836241556823134149880435791015625 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (1184147179162234247128836361310103369426598446995474329464194409453043086797279587181836862058725438052712733890151250311043381511813921330331197496387486467559272951984705321970147084702095387255027178741220606536275174944711880332760025680725180729627424 / 7553478040450797649404571065430173392259685840705982743173554180633730757765714455435317482318204971863514573069938813428395954281566756084860910936724978425848282650942174624157300290162907002368033340054912526119842094786836241556823134149880435791015625 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (1997113784173756574808547617797034058257708915678908129192589699432211339457543218577080479279523721274980520881005449398876574949392472235266624562137000487254401299722980641471629873299747861280873665135489000043178864658087777873550380910262265168137216 / 7553478040450797649404571065430173392259685840705982743173554180633730757765714455435317482318204971863514573069938813428395954281566756084860910936724978425848282650942174624157300290162907002368033340054912526119842094786836241556823134149880435791015625 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-2989937669009193983327311860157170542741009495156575201111348409306175502314559918049785692476715980541303377520092628991714657868312167641077917096836383919313279345131660541063844496130597365158250410776264438164634278966650853634412002362223795331465216 / 5395341457464855463860407903878695280185489886218559102266824414738379112689796039596655344513003551331081837907099152448854253058261968632043507811946413161320201893530124731540928778687790715977166671467794661514172924847740172540587952964200311279296875 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (398560617492286666650688838474496098203317647706418162362087352665074607565200965584106979280822545153026268547674061908598700544072311720171286687353061181122991808855322928749894676395879956692645786757431863883618070942989032043198472459769765520042098688 / 793115194247333753187479961870168206187267013274128188033223188966541729565400017820708335643411522045669030172343575409981575199564509388910395648356122734714069678348928335536516530467105235248643500705765815242583419952617805363466429085737445758056640625 : ℝ)

lemma scale_eq : scale = (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) := rfl

lemma k2Scale_eq : k2Scale = (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (4736588716648936988515345445240413477706393787981897317856777637812172347189118348727347448234901752210850935560605001244173526047255685321324789985549945870237091807938821287880588338808381549020108714964882426145100699778847521331040102722900722918509696 / 7553478040450797649404571065430173392259685840705982743173554180633730757765714455435317482318204971863514573069938813428395954281566756084860910936724978425848282650942174624157300290162907002368033340054912526119842094786836241556823134149880435791015625 : ℝ) := rfl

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
    0 < leadingDerivative (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous (Forty-One)
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) < 0 := by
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
    0 < leadingDerivative (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ∧
      leadingDerivative (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the Forty-One scale, so the two
derivative signs bracket the critical point in increasing order. -/
lemma scale_lt_prev_scale :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) := by
  norm_num

/-- The new scale is the `k = 1` intermediate fraction and `k2Scale` is the
`k = 2` intermediate fraction; the critical point is bracketed below `k2Scale`
and `k2Scale` lies strictly between the new scale and the previous scale. -/
lemma new_lt_k2_lt_prev :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) < k2Scale ∧
      k2Scale < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) := by
  constructor
  · rw [k2Scale_eq]; norm_num
  · rw [k2Scale_eq]; norm_num

lemma k2_derivative_bracket :
    0 < leadingDerivative (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ∧
      leadingDerivative k2Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k2_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Forty-One and Forty convergents. -/
lemma scale_recurrence_num :
    (7626370838582463617025889166580337136 : ℤ) = 1 * 6302514511881291253009860810533117521 + 1323856326701172364016028356047219615 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Forty-One and Forty convergents. -/
lemma scale_recurrence_den :
    (6962453766330118527725020474835377425 : ℤ) = 1 * 5753846335218916703413842720698347834 + 1208607431111201824311177754137029591 := by
  norm_num

/-- The new and Forty-One continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (7626370838582463617025889166580337136 : ℤ) * 5753846335218916703413842720698347834 - 6302514511881291253009860810533117521 * 6962453766330118527725020474835377425 = -1 := by
  norm_num

/-- The new and Forty continued-fraction scales have determinant `1`. -/
lemma scale_determinant_forty :
    (7626370838582463617025889166580337136 : ℤ) * 1208607431111201824311177754137029591 - 1323856326701172364016028356047219615 * 6962453766330118527725020474835377425 = 1 := by
  norm_num

/-- The `k = 2` intermediate fraction is the sum of the new and Forty-One
convergents. -/
lemma k2_num_eq :
    (13928885350463754870035749977113454657 : ℤ) = 7626370838582463617025889166580337136 + 6302514511881291253009860810533117521 := by
  norm_num

lemma k2_den_eq :
    (12716300101549035231138863195533725259 : ℤ) = 6962453766330118527725020474835377425 + 5753846335218916703413842720698347834 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (7626370838582463617025889166580337136 : ℤ) = 1 * 6302514511881291253009860810533117521 + 1323856326701172364016028356047219615 ∧
      (6962453766330118527725020474835377425 : ℤ) = 1 * 5753846335218916703413842720698347834 + 1208607431111201824311177754137029591 ∧
      (7626370838582463617025889166580337136 : ℤ) * 5753846335218916703413842720698347834 - 6302514511881291253009860810533117521 * 6962453766330118527725020474835377425 = -1 ∧
      0 < leadingDerivative (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ∧
      leadingDerivative k2Scale < 0 ∧
      (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) < k2Scale ∧
      k2Scale < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) :=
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
    (hs : s ^ 2 ≤ (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous (Forty-One) scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the new (lower) and Forty-One (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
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
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2 < s ^ 2 ∧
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
`6302514511881291253009860810533117521 / 5753846335218916703413842720698347834` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale6302514511881291253009860810533117521.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale6302514511881291253009860810533117521.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale6302514511881291253009860810533117521.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Forty-One walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale6302514511881291253009860810533117521.walkConstant < walkConstant :=
  ⟨scale_lt_prev_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`6302514511881291253009860810533117521 / 5753846335218916703413842720698347834` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale6302514511881291253009860810533117521.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale6302514511881291253009860810533117521.policyConstant_eq,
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
    (4736588716648936988515345445240413477706393787981897317856777637812172347189118348727347448234901752210850935560605001244173526047255685321324789985549945870237091807938821287880588338808381549020108714964882426145100699778847521331040102722900722918509696 / 7553478040450797649404571065430173392259685840705982743173554180633730757765714455435317482318204971863514573069938813428395954281566756084860910936724978425848282650942174624157300290162907002368033340054912526119842094786836241556823134149880435791015625 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (1184147179162234247128836361310103369426598446995474329464194409453043086797279587181836862058725438052712733890151250311043381511813921330331197496387486467559272951984705321970147084702095387255027178741220606536275174944711880332760025680725180729627424 / 7553478040450797649404571065430173392259685840705982743173554180633730757765714455435317482318204971863514573069938813428395954281566756084860910936724978425848282650942174624157300290162907002368033340054912526119842094786836241556823134149880435791015625 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (1184147179162234247128836361310103369426598446995474329464194409453043086797279587181836862058725438052712733890151250311043381511813921330331197496387486467559272951984705321970147084702095387255027178741220606536275174944711880332760025680725180729627424 / 7553478040450797649404571065430173392259685840705982743173554180633730757765714455435317482318204971863514573069938813428395954281566756084860910936724978425848282650942174624157300290162907002368033340054912526119842094786836241556823134149880435791015625 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale7626370838582463617025889166580337136
