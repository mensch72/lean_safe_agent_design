import Trial.Rules.RoughCapFourLedgerWalkThirtySeven56787840202890095734904477235297399

/-!
# Scale Thirty-Eight for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (316767121624570567070280969702980554 / 289190820337092418142046049986800121) / sqrt n`.

This convergent has partial quotient `5` from the Thirty-Seven and Thirty-Six
convergents.  The exact integer certificates are
`p = 5 * p(Thirty-Seven) + p(Thirty-Six)`,
`q = 5 * q(Thirty-Seven) + q(Thirty-Six)` and determinant `-1`.
The derivative of the leading polynomial is positive at the new (lower) scale,
which is the `k = 5` intermediate fraction between the Thirty-Six and
Thirty-Seven scales, while it is negative at the `k = 6` intermediate fraction
`373554961827460662805185446938277953 / 341034970099924569885039604176629228` and at the Thirty-Seven scale.  Thus the unique positive
critical point lies strictly between the `k = 5` and `k = 6` intermediate
fractions, confirming that the next partial quotient is exactly `5` (not
assumed from an approximate expansion).  All determinant, derivative-sign,
and strict-improvement certificates in this file are exact rational calculations.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-Seven walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale316767121624570567070280969702980554

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 316767121624570567070280969702980554 / 289190820337092418142046049986800121

/-- The `k = 6` intermediate fraction between the Thirty-Seven and Thirty-Six
convergents, used to certify that the next partial quotient is exactly `5`. -/
noncomputable def k6Scale : ℝ := 373554961827460662805185446938277953 / 341034970099924569885039604176629228

/-- The leading coefficient at scale
`a = (316767121624570567070280969702980554 / 289190820337092418142046049986800121) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (883952608167163591199764123568361019550392957665880653857284459841056460984629620681378302483635792928470652707650895021259314918253074203206015940987772830663599432624268154444731000029664284558663044610844516147832459086321604589663163645487514671 / 1409646691746902078746770940801656596418942004893823545261879427286754605154588798689467139109999768659495706823315999992500032404991441445099550572148955108758685106840860425734002682226637759231598656543317852675847072661222374521930459423443193675 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (883952608167163591199764123568361019550392957665880653857284459841056460984629620681378302483635792928470652707650895021259314918253074203206015940987772830663599432624268154444731000029664284558663044610844516147832459086321604589663163645487514671 / 5638586766987608314987083763206626385675768019575294181047517709147018420618355194757868556439999074637982827293263999970000129619965765780398202288595820435034740427363441702936010728906551036926394626173271410703388290644889498087721837693772774700 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (1490823074523511914356871942276129734896143557768995378001037637055315500101926008221403148562295829802655034755671359604323362015971567112737468935864948060626641897803043714826763627831565254136420577133456094518217884786434667190051637312499423111 / 5638586766987608314987083763206626385675768019575294181047517709147018420618355194757868556439999074637982827293263999970000129619965765780398202288595820435034740427363441702936010728906551036926394626173271410703388290644889498087721837693772774700 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-312473698050515540733241305975745068069112114869430109799023609027339917785741790571367659907177278915796875470691923377656387648366157633185486923462307544840375403537904663772648331868381518419865481576137454034192290733324009454514297606874605053 / 563858676698760831498708376320662638567576801957529418104751770914701842061835519475786855643999907463798282729326399997000012961996576578039820228859582043503474042736344170293601072890655103692639462617327141070338829064488949808772183769377277470 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (85006010725861430022201049017228874460193408294290252883993599143451781048789218589731797985477958448677413310553204731443681454533570993695534393521014835033736005542300240710990377815232579647592452505569020897247653752280692566229092980996409402 / 169157603009628249449612512896198791570273040587258825431425531274410552618550655842736056693199972239139484818797919999100003888598972973411946068657874613051042212820903251088080321867196531107791838785198142321101648719346684942631655130813183241 : ℝ)

lemma scale_eq : scale = (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) := rfl

lemma k6Scale_eq : k6Scale = (373554961827460662805185446938277953 / 341034970099924569885039604176629228 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (883952608167163591199764123568361019550392957665880653857284459841056460984629620681378302483635792928470652707650895021259314918253074203206015940987772830663599432624268154444731000029664284558663044610844516147832459086321604589663163645487514671 / 1409646691746902078746770940801656596418942004893823545261879427286754605154588798689467139109999768659495706823315999992500032404991441445099550572148955108758685106840860425734002682226637759231598656543317852675847072661222374521930459423443193675 : ℝ) := rfl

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
    0 < leadingDerivative (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous (Thirty-Seven)
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is also decreasing at the `k = 6` intermediate
fraction, so the critical point lies below that fraction. -/
lemma leadingDerivative_k6_neg :
    leadingDerivative k6Scale < 0 := by
  rw [leadingDerivative, k6Scale_eq]
  norm_num

/-- The derivative is positive at the new scale and negative at the previous
scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ∧
      leadingDerivative (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the Thirty-Seven scale, so the two
derivative signs bracket the critical point in increasing order. -/
lemma scale_lt_prev_scale :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) := by
  norm_num

/-- The new scale is the `k = 5` intermediate fraction and `k6Scale` is the
`k = 6` intermediate fraction; the critical point is bracketed below `k6Scale`
and `k6Scale` lies strictly between the new scale and the previous scale. -/
lemma new_lt_k6_lt_prev :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) < k6Scale ∧
      k6Scale < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) := by
  constructor
  · rw [k6Scale_eq]; norm_num
  · rw [k6Scale_eq]; norm_num

lemma k6_derivative_bracket :
    0 < leadingDerivative (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ∧
      leadingDerivative k6Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k6_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 5)
from the Thirty-Seven and Thirty-Six convergents. -/
lemma scale_recurrence_num :
    (316767121624570567070280969702980554 : ℤ) = 5 * 56787840202890095734904477235297399 + 32827920610120088395758583526493559 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 5)
from the Thirty-Seven and Thirty-Six convergents. -/
lemma scale_recurrence_den :
    (289190820337092418142046049986800121 : ℤ) = 5 * 51844149762832151742993554189829107 + 29970071522931659427078279037654586 := by
  norm_num

/-- The new and Thirty-Seven continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (316767121624570567070280969702980554 : ℤ) * 51844149762832151742993554189829107 - 56787840202890095734904477235297399 * 289190820337092418142046049986800121 = -1 := by
  norm_num

/-- The new and Thirty-Six continued-fraction scales have determinant `5`. -/
lemma scale_determinant_thirtySix :
    (316767121624570567070280969702980554 : ℤ) * 29970071522931659427078279037654586 - 32827920610120088395758583526493559 * 289190820337092418142046049986800121 = 5 := by
  norm_num

/-- The `k = 6` intermediate fraction is the sum of the new and Thirty-Seven
convergents. -/
lemma k6_num_eq :
    (373554961827460662805185446938277953 : ℤ) = 316767121624570567070280969702980554 + 56787840202890095734904477235297399 := by
  norm_num

lemma k6_den_eq :
    (341034970099924569885039604176629228 : ℤ) = 289190820337092418142046049986800121 + 51844149762832151742993554189829107 := by
  norm_num

/-- Combined exact certificate for the partial quotient `5`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_five_certificate :
    (316767121624570567070280969702980554 : ℤ) = 5 * 56787840202890095734904477235297399 + 32827920610120088395758583526493559 ∧
      (289190820337092418142046049986800121 : ℤ) = 5 * 51844149762832151742993554189829107 + 29970071522931659427078279037654586 ∧
      (316767121624570567070280969702980554 : ℤ) * 51844149762832151742993554189829107 - 56787840202890095734904477235297399 * 289190820337092418142046049986800121 = -1 ∧
      0 < leadingDerivative (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ∧
      leadingDerivative k6Scale < 0 ∧
      (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) < k6Scale ∧
      k6Scale < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_pos, leadingDerivative_k6_neg,
    new_lt_k6_lt_prev.1, new_lt_k6_lt_prev.2⟩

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
    (hs : s ^ 2 ≤ (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous (Thirty-Seven) scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the new (lower) and Thirty-Seven (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_prev_sq_le hle'
    linarith

/-- The leading derivative is negative at every scale with `s²` at least the
`k = 6` intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k6_sq_le {s : ℝ}
    (hs : k6Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k6Scale ^ 2 < s ^ 2
  · have hk6Sq : leadingDerivativeSq (k6Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k6_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk6Sq
  · have heq : s ^ 2 = k6Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k6_neg

/-- Every critical point of the leading polynomial has its square between the
new `k = 5` intermediate fraction and the `k = 6` intermediate fraction. -/
theorem critical_sq_bracket_k6 {s : ℝ} (hroot : leadingDerivative s = 0) :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < k6Scale ^ 2 := by
  constructor
  · exact (critical_sq_bracket hroot).1
  · by_contra hle
    have hle' : k6Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k6_sq_le hle'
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
`56787840202890095734904477235297399 / 51844149762832151742993554189829107` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale56787840202890095734904477235297399.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale56787840202890095734904477235297399.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale56787840202890095734904477235297399.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `5`, and the new
scale strictly improves the Thirty-Seven walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale56787840202890095734904477235297399.walkConstant < walkConstant :=
  ⟨scale_lt_prev_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`56787840202890095734904477235297399 / 51844149762832151742993554189829107` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale56787840202890095734904477235297399.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale56787840202890095734904477235297399.policyConstant_eq,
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
    (883952608167163591199764123568361019550392957665880653857284459841056460984629620681378302483635792928470652707650895021259314918253074203206015940987772830663599432624268154444731000029664284558663044610844516147832459086321604589663163645487514671 / 1409646691746902078746770940801656596418942004893823545261879427286754605154588798689467139109999768659495706823315999992500032404991441445099550572148955108758685106840860425734002682226637759231598656543317852675847072661222374521930459423443193675 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (883952608167163591199764123568361019550392957665880653857284459841056460984629620681378302483635792928470652707650895021259314918253074203206015940987772830663599432624268154444731000029664284558663044610844516147832459086321604589663163645487514671 / 5638586766987608314987083763206626385675768019575294181047517709147018420618355194757868556439999074637982827293263999970000129619965765780398202288595820435034740427363441702936010728906551036926394626173271410703388290644889498087721837693772774700 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (883952608167163591199764123568361019550392957665880653857284459841056460984629620681378302483635792928470652707650895021259314918253074203206015940987772830663599432624268154444731000029664284558663044610844516147832459086321604589663163645487514671 / 5638586766987608314987083763206626385675768019575294181047517709147018420618355194757868556439999074637982827293263999970000129619965765780398202288595820435034740427363441702936010728906551036926394626173271410703388290644889498087721837693772774700 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale316767121624570567070280969702980554
