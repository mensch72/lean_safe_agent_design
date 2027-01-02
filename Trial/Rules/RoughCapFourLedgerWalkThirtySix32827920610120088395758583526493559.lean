import Trial.Rules.RoughCapFourLedgerWalkThirtyFive23959919592770007339145893708803840

/-!
# Scale Thirty-Six for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (32827920610120088395758583526493559 / 29970071522931659427078279037654586) / sqrt n`.

This convergent is the mediant of the Thirty-Five and Thirty-Four convergents:
`p = p(Thirty-Five) + p(Thirty-Four)` and similarly for `q`, so the recurrence
has partial quotient `1`.  Its determinant with Thirty-Five is `-1` (and with
Thirty-Four is `+1`).  The derivative of the leading polynomial is positive at
the new (lower) scale and negative at Thirty-Five and at the next intermediate
fraction `56787840202890095734904477235297399 / 51844149762832151742993554189829107`,
which is the sum of the new and Thirty-Five scales.  The unique positive
critical point lies strictly between the new scale and that intermediate
fraction, confirming that the partial quotient is exactly `1` (not assumed from
an approximate expansion).  The new convergent strictly improves the
Thirty-Five walk constant; its scale is slightly lower than Thirty-Five's
because the convergents alternate around the critical point.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-Five walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale32827920610120088395758583526493559

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 32827920610120088395758583526493559 / 29970071522931659427078279037654586

/-- The next intermediate fraction toward the Thirty-Five convergent, used to
certify that the partial quotient is exactly `1`. -/
noncomputable def k3Scale : ℝ := 56787840202890095734904477235297399 / 51844149762832151742993554189829107

/-- The leading coefficient at scale
`a = (32827920610120088395758583526493559 / 29970071522931659427078279037654586) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (348636719242565545161137498576526241030880436011763301822150516527809048589953458765888081380456112963573269180069925023957129779255058405184866443354627432977862854488181895000132795781650151712172573334352596170209965300849915715317710655488937 / 555973921408281472145067021583719904678166541781315735799036551602652981820269273444138497800150851292016607113618443029583818449696520199859617249055316307335753949419240606175575335004345895994167590815193119205617545763510696513554580625817600 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (348636719242565545161137498576526241030880436011763301822150516527809048589953458765888081380456112963573269180069925023957129779255058405184866443354627432977862854488181895000132795781650151712172573334352596170209965300849915715317710655488937 / 2223895685633125888580268086334879618712666167125262943196146206410611927281077093776553991200603405168066428454473772118335273798786080799438468996221265229343015797676962424702301340017383583976670363260772476822470183054042786054218322503270400 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (36749401273805436561330019697061785991325193742571719844736352778069726749325791507389048605098534987524900898642930371772618748340440617370185317744833113860495969744055130418616528911227462736349677815299647316085493619130755625700577660733327 / 138993480352070368036266755395929976169541635445328933949759137900663245455067318361034624450037712823004151778404610757395954612424130049964904312263829076833938487354810151543893833751086473998541897703798279801404386440877674128388645156454400 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-15405210066041553184896251405105284206522372938002928803438082011097534061403138407288172902642192152433788031712539086345893749602956515303432269232369342045634925989116168961667686037467737818375293804813144653726263469717287964280388763902937 / 27798696070414073607253351079185995233908327089065786789951827580132649091013463672206924890007542564600830355680922151479190922484826009992980862452765815366787697470962030308778766750217294799708379540759655960280877288175534825677729031290880 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (41086923295954163035664481684929774973931606033948147624486125596370717935840917985463724666548257329677129437543324622146656444678899129495882367508945951601493578101087222460525281263887579605353838096561258593492311492388822760323689069319 / 81760870795335510609568679644664691864436256144311137617505375235684262032392540212373308500022184013531853987296829857291738007308311794097002536625781809902316757267535383261114019853580278822671704531646046942002580259339808310816850092032 : ℝ)

lemma scale_eq : scale = (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) := rfl

lemma k3Scale_eq : k3Scale = (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (348636719242565545161137498576526241030880436011763301822150516527809048589953458765888081380456112963573269180069925023957129779255058405184866443354627432977862854488181895000132795781650151712172573334352596170209965300849915715317710655488937 / 555973921408281472145067021583719904678166541781315735799036551602652981820269273444138497800150851292016607113618443029583818449696520199859617249055316307335753949419240606175575335004345895994167590815193119205617545763510696513554580625817600 : ℝ) := rfl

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
    0 < leadingDerivative (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous (Thirty-Five)
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is negative at the next intermediate fraction, so
the critical point lies below that fraction. -/
lemma leadingDerivative_k3_neg :
    leadingDerivative k3Scale < 0 := by
  rw [leadingDerivative, k3Scale_eq]
  norm_num

/-- The derivative is positive at the new scale and negative at the previous
(Thirty-Five) scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ∧
      leadingDerivative (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the previous (Thirty-Five) scale. -/
lemma new_scale_lt_prev :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) := by
  norm_num

/-- The intermediate fraction lies strictly between the new scale and the
previous (Thirty-Five) scale. -/
lemma new_lt_k3_lt_prev :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) < k3Scale ∧
      k3Scale < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) := by
  constructor
  · rw [k3Scale_eq]; norm_num
  · rw [k3Scale_eq]; norm_num

lemma k3_derivative_bracket :
    0 < leadingDerivative (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ∧
      leadingDerivative k3Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k3_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Thirty-Five and Thirty-Four convergents. -/
lemma scale_recurrence_num :
    (32827920610120088395758583526493559 : ℤ) = 1 * 23959919592770007339145893708803840 + 8868001017350081056612689817689719 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Thirty-Five and Thirty-Four convergents. -/
lemma scale_recurrence_den :
    (29970071522931659427078279037654586 : ℤ) = 1 * 21874078239900492315915275152174521 + 8095993283031167111163003885480065 := by
  norm_num

/-- The new and Thirty-Five continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (32827920610120088395758583526493559 : ℤ) * 21874078239900492315915275152174521 - 23959919592770007339145893708803840 * 29970071522931659427078279037654586 = -1 := by
  norm_num

/-- The new and Thirty-Four continued-fraction scales have determinant `+1`. -/
lemma scale_determinant_thirtyFour :
    (32827920610120088395758583526493559 : ℤ) * 8095993283031167111163003885480065 - 8868001017350081056612689817689719 * 29970071522931659427078279037654586 = 1 := by
  norm_num

/-- The next intermediate fraction is the sum of the new and Thirty-Five
convergents. -/
lemma k3_num_eq :
    (56787840202890095734904477235297399 : ℤ) = 32827920610120088395758583526493559 + 23959919592770007339145893708803840 := by
  norm_num

lemma k3_den_eq :
    (51844149762832151742993554189829107 : ℤ) = 29970071522931659427078279037654586 + 21874078239900492315915275152174521 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinants, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (32827920610120088395758583526493559 : ℤ) = 1 * 23959919592770007339145893708803840 + 8868001017350081056612689817689719 ∧
      (29970071522931659427078279037654586 : ℤ) = 1 * 21874078239900492315915275152174521 + 8095993283031167111163003885480065 ∧
      (32827920610120088395758583526493559 : ℤ) * 21874078239900492315915275152174521 - 23959919592770007339145893708803840 * 29970071522931659427078279037654586 = -1 ∧
      (32827920610120088395758583526493559 : ℤ) * 8095993283031167111163003885480065 - 8868001017350081056612689817689719 * 29970071522931659427078279037654586 = 1 ∧
      0 < leadingDerivative (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ∧
      leadingDerivative k3Scale < 0 ∧
      (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) < k3Scale ∧
      k3Scale < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    scale_determinant_thirtyFour, leadingDerivative_new_pos,
    leadingDerivative_k3_neg, new_lt_k3_lt_prev.1, new_lt_k3_lt_prev.2⟩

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
    (hs : s ^ 2 ≤ (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
next intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k3_sq_le {s : ℝ}
    (hs : k3Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k3Scale ^ 2 < s ^ 2
  · have hk3Sq : leadingDerivativeSq (k3Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k3_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk3Sq
  · have heq : s ^ 2 = k3Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k3_neg

/-- The leading derivative is negative at every scale with `s²` at least the
previous (Thirty-Five) scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the new scale and the next intermediate fraction. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < k3Scale ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : k3Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k3_sq_le hle'
    linarith

/-- Every critical point of the leading polynomial also has its square strictly
between the new scale and the previous (Thirty-Five) scale. -/
theorem critical_sq_bracket_prev {s : ℝ} (hroot : leadingDerivative s = 0) :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 := by
  constructor
  · exact (critical_sq_bracket hroot).1
  · have hk3 := (critical_sq_bracket hroot).2
    have hk3_prev : k3Scale ^ 2 < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ^ 2 := by
      rw [k3Scale_eq]
      norm_num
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
`23959919592770007339145893708803840 / 21874078239900492315915275152174521` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale23959919592770007339145893708803840.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale23959919592770007339145893708803840.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale23959919592770007339145893708803840.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Thirty-Five walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) < (23959919592770007339145893708803840 / 21874078239900492315915275152174521 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale23959919592770007339145893708803840.walkConstant < walkConstant :=
  ⟨new_scale_lt_prev, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`23959919592770007339145893708803840 / 21874078239900492315915275152174521` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale23959919592770007339145893708803840.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale23959919592770007339145893708803840.policyConstant_eq,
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
    (348636719242565545161137498576526241030880436011763301822150516527809048589953458765888081380456112963573269180069925023957129779255058405184866443354627432977862854488181895000132795781650151712172573334352596170209965300849915715317710655488937 / 555973921408281472145067021583719904678166541781315735799036551602652981820269273444138497800150851292016607113618443029583818449696520199859617249055316307335753949419240606175575335004345895994167590815193119205617545763510696513554580625817600 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (348636719242565545161137498576526241030880436011763301822150516527809048589953458765888081380456112963573269180069925023957129779255058405184866443354627432977862854488181895000132795781650151712172573334352596170209965300849915715317710655488937 / 2223895685633125888580268086334879618712666167125262943196146206410611927281077093776553991200603405168066428454473772118335273798786080799438468996221265229343015797676962424702301340017383583976670363260772476822470183054042786054218322503270400 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < (348636719242565545161137498576526241030880436011763301822150516527809048589953458765888081380456112963573269180069925023957129779255058405184866443354627432977862854488181895000132795781650151712172573334352596170209965300849915715317710655488937 / 2223895685633125888580268086334879618712666167125262943196146206410611927281077093776553991200603405168066428454473772118335273798786080799438468996221265229343015797676962424702301340017383583976670363260772476822470183054042786054218322503270400 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale32827920610120088395758583526493559
