import Trial.Rules.RoughCapFourLedgerWalkFortyTwo7626370838582463617025889166580337136

/-!
# Scale Forty-Three for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259) / sqrt n`.

This convergent has partial quotient `1` from the Forty-Two and Forty-One
convergents.  The exact integer certificates are
`p = 1 * p(Forty-Two) + p(Forty-One)`,
`q = 1 * q(Forty-Two) + q(Forty-One)`, determinant `1` against Forty-Two and
determinant `-1` against Forty-One. The derivative of the leading polynomial is
negative at the new (upper) scale, which is the `k = 1` intermediate fraction
between the Forty-Two and Forty-One scales, while it is positive at the
`k = 2` intermediate fraction
`21555256189046218487061639143693791793 / 19678753867879153758863883670369102684`
and at the Forty-Two scale. Thus the unique positive critical point lies
strictly between the `k = 2` and `k = 1` intermediate fractions, confirming
that the next partial quotient is exactly `1` (not assumed from an approximate
expansion). All determinant, derivative-sign, and strict-improvement
certificates in this file are exact rational calculations.

The scale itself is strictly above the Forty-Two scale, as expected for this
convergent, while the leading coefficient strictly improves the Forty-Two walk
constant. The finite-horizon correction is a nonnegative quadratic for every
`n ≥ 2`. This is an explicit rational no-lot two-person lower bound, not a
claim about the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale13928885350463754870035749977113454657

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 13928885350463754870035749977113454657 / 12716300101549035231138863195533725259

/-- The `k = 2` intermediate fraction between the Forty-Two and Forty-One
convergents, used to certify that the next partial quotient is exactly `1`. -/
noncomputable def k2Scale : ℝ := 21555256189046218487061639143693791793 / 19678753867879153758863883670369102684

/-- The leading coefficient at scale
`a = (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (863145579482379187600365563495510041957746913688368873297024613692003968535450279138591970756543258259779381846610948247638825623094293316087270291410005107055396477875916949323673047824767121770694348022508149994941334290030216669676092674174631416321679989427203 / 1376465547328532366443804193397102949862662310440116973646419207043737769350302173234574804856900196751906365741297722629868846062023264965160496242086884815486548505256715574922304539868627636738215901029796021062110610938391658139545832128349346163936609720806400 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (863145579482379187600365563495510041957746913688368873297024613692003968535450279138591970756543258259779381846610948247638825623094293316087270291410005107055396477875916949323673047824767121770694348022508149994941334290030216669676092674174631416321679989427203 / 5505862189314129465775216773588411799450649241760467894585676828174951077401208692938299219427600787007625462965190890519475384248093059860641984968347539261946194021026862299689218159474510546952863604119184084248442443753566632558183328513397384655746438883225600 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (90983196856094462785009831563932914249968230641272725426431911352937017565862535448804865561211312534085649004052098272146212900779943489315127286993799324371100870586451804087954371039503207288639362235392637544011968543369346669545660553515578553070403757715839 / 344116386832133091610951048349275737465665577610029243411604801760934442337575543308643701214225049187976591435324430657467211515505816241290124060521721203871637126314178893730576134967156909184553975257449005265527652734597914534886458032087336540984152430201600 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-38139812118441296653705588984002955499371522647466165514788076362911962201239702406181868337944341139125301051549756489819113874365977630026208331039946176801995057159370029409196109584550239294398738834318389472255773385683961180994870071414910431248929174147311 / 68823277366426618322190209669855147493133115522005848682320960352186888467515108661728740242845009837595318287064886131493442303101163248258024812104344240774327425262835778746115226993431381836910795051489801053105530546919582906977291606417467308196830486040320 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (101721919293188931952948755270131293306629438753276391533070437338917108173210355549154163612011978909100422907434100761683442145324146267629290984147920716453199862269222981618483871478933687068019194583894310232850940552302201098958615752310465807050780780993 / 202421404018901818594677087264279845568038575064723084359767530447608495492691496063908059537779440698809759667837900386745418538532833083111837682659836002277433603714222878665044785274798181873267044269087650156192736902704655608756740018874903847637736723648 : ℝ)

lemma scale_eq : scale = (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) := rfl

lemma k2Scale_eq : k2Scale = (21555256189046218487061639143693791793 / 19678753867879153758863883670369102684 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (863145579482379187600365563495510041957746913688368873297024613692003968535450279138591970756543258259779381846610948247638825623094293316087270291410005107055396477875916949323673047824767121770694348022508149994941334290030216669676092674174631416321679989427203 / 1376465547328532366443804193397102949862662310440116973646419207043737769350302173234574804856900196751906365741297722629868846062023264965160496242086884815486548505256715574922304539868627636738215901029796021062110610938391658139545832128349346163936609720806400 : ℝ) := rfl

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
    leadingDerivative (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Forty-Two)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is positive at the `k = 2` intermediate fraction,
so the critical point lies above that fraction. -/
lemma leadingDerivative_k2_pos :
    0 < leadingDerivative k2Scale := by
  rw [leadingDerivative, k2Scale_eq]
  norm_num

/-- The derivative is negative at the new scale and positive at the previous
(Forty-Two) scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) < 0 ∧
      0 < leadingDerivative (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) :=
  ⟨leadingDerivative_new_neg, leadingDerivative_prev_pos⟩

/-- The previous (Forty-Two) scale is strictly smaller than the new
(Forty-Three) scale, so the derivative signs bracket the critical point in
increasing order. -/
lemma prev_scale_lt_new_scale :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) < (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) := by
  norm_num

lemma prev_lt_k2 :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) < k2Scale := by
  rw [k2Scale_eq]
  norm_num

lemma k2_lt_new :
    k2Scale < (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) := by
  rw [k2Scale_eq]
  norm_num

/-- The previous (Forty-Two) scale, the `k = 2` intermediate fraction, and the
new scale are strictly increasing. -/
lemma prev_lt_k2_lt_new :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) < k2Scale ∧
      k2Scale < (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) :=
  ⟨prev_lt_k2, k2_lt_new⟩

lemma k2_derivative_bracket :
    0 < leadingDerivative k2Scale ∧
      leadingDerivative (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) < 0 :=
  ⟨leadingDerivative_k2_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Forty-Two and Forty-One convergents. -/
lemma scale_recurrence_num :
    (13928885350463754870035749977113454657 : ℤ) = 1 * 7626370838582463617025889166580337136 + 6302514511881291253009860810533117521 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Forty-Two and Forty-One convergents. -/
lemma scale_recurrence_den :
    (12716300101549035231138863195533725259 : ℤ) = 1 * 6962453766330118527725020474835377425 + 5753846335218916703413842720698347834 := by
  norm_num

/-- The new and Forty-Two continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (13928885350463754870035749977113454657 : ℤ) * 6962453766330118527725020474835377425 - 7626370838582463617025889166580337136 * 12716300101549035231138863195533725259 = 1 := by
  norm_num

/-- The new and Forty-One continued-fraction scales have determinant `-1`. -/
lemma scale_determinant_fortyOne :
    (13928885350463754870035749977113454657 : ℤ) * 5753846335218916703413842720698347834 - 6302514511881291253009860810533117521 * 12716300101549035231138863195533725259 = -1 := by
  norm_num

/-- The `k = 2` intermediate fraction is the sum of the new and Forty-Two
convergents. -/
lemma k2_num_eq :
    (21555256189046218487061639143693791793 : ℤ) = 13928885350463754870035749977113454657 + 7626370838582463617025889166580337136 := by
  norm_num

lemma k2_den_eq :
    (19678753867879153758863883670369102684 : ℤ) = 12716300101549035231138863195533725259 + 6962453766330118527725020474835377425 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (13928885350463754870035749977113454657 : ℤ) = 1 * 7626370838582463617025889166580337136 + 6302514511881291253009860810533117521 ∧
      (12716300101549035231138863195533725259 : ℤ) = 1 * 6962453766330118527725020474835377425 + 5753846335218916703413842720698347834 ∧
      (13928885350463754870035749977113454657 : ℤ) * 6962453766330118527725020474835377425 - 7626370838582463617025889166580337136 * 12716300101549035231138863195533725259 = 1 ∧
      leadingDerivative (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) < 0 ∧
      0 < leadingDerivative k2Scale ∧
      (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) < k2Scale ∧
      k2Scale < (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_neg, leadingDerivative_k2_pos,
    prev_lt_k2, k2_lt_new⟩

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
    (hs : (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Forty-Two) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every critical point of the leading polynomial has its square in the bracket
between the previous (Forty-Two) and new (Forty-Three) continued-fraction
scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
    linarith

/-- The leading derivative is positive at every scale with `s²` at most the
`k = 2` intermediate fraction squared. -/
lemma leadingDerivative_pos_of_k2_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ k2Scale ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < k2Scale ^ 2
  · have hk2Sq : 0 < leadingDerivativeSq (k2Scale ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k2_pos
    exact hk2Sq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = k2Scale ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k2_pos

/-- Every critical point of the leading polynomial has its square between the
`k = 2` intermediate fraction and the new `k = 1` intermediate fraction. -/
theorem critical_sq_bracket_k2 {s : ℝ} (hroot : leadingDerivative s = 0) :
    k2Scale ^ 2 < s ^ 2 ∧
      s ^ 2 < (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k2Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k2_sq_le hle'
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
`7626370838582463617025889166580337136 / 6962453766330118527725020474835377425` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale7626370838582463617025889166580337136.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale7626370838582463617025889166580337136.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale7626370838582463617025889166580337136.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Forty-Two walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) <
      (13928885350463754870035749977113454657 / 12716300101549035231138863195533725259 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale7626370838582463617025889166580337136.walkConstant < walkConstant :=
  ⟨prev_scale_lt_new_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`7626370838582463617025889166580337136 / 6962453766330118527725020474835377425` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale7626370838582463617025889166580337136.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale7626370838582463617025889166580337136.policyConstant_eq,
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
    (863145579482379187600365563495510041957746913688368873297024613692003968535450279138591970756543258259779381846610948247638825623094293316087270291410005107055396477875916949323673047824767121770694348022508149994941334290030216669676092674174631416321679989427203 / 1376465547328532366443804193397102949862662310440116973646419207043737769350302173234574804856900196751906365741297722629868846062023264965160496242086884815486548505256715574922304539868627636738215901029796021062110610938391658139545832128349346163936609720806400 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (863145579482379187600365563495510041957746913688368873297024613692003968535450279138591970756543258259779381846610948247638825623094293316087270291410005107055396477875916949323673047824767121770694348022508149994941334290030216669676092674174631416321679989427203 / 5505862189314129465775216773588411799450649241760467894585676828174951077401208692938299219427600787007625462965190890519475384248093059860641984968347539261946194021026862299689218159474510546952863604119184084248442443753566632558183328513397384655746438883225600 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (863145579482379187600365563495510041957746913688368873297024613692003968535450279138591970756543258259779381846610948247638825623094293316087270291410005107055396477875916949323673047824767121770694348022508149994941334290030216669676092674174631416321679989427203 / 5505862189314129465775216773588411799450649241760467894585676828174951077401208692938299219427600787007625462965190890519475384248093059860641984968347539261946194021026862299689218159474510546952863604119184084248442443753566632558183328513397384655746438883225600 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale13928885350463754870035749977113454657
