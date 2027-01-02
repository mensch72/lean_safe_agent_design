import Trial.Rules.RoughCapFourLedgerWalkFortyFour49413026889973728227133139097920701107

/-!
# Scale Forty-Five for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461) / sqrt n`.

This convergent has partial quotient `1` from the Forty-Four and Forty-Three
convergents.  The exact integer certificates are
`p = 1 * p(Forty-Four) + p(Forty-Three)`,
`q = 1 * q(Forty-Four) + q(Forty-Three)`, determinant `1` against Forty-Four and
determinant `-1` against Forty-Three. The derivative of the leading polynomial is
negative at the new (upper) scale, which is the `k = 1` intermediate fraction
between the Forty-Four and Forty-Three scales, while it is positive at the
`k = 2` intermediate fraction
`112754939130411211324302028172954856871 / 102939008243503483673422083318406831663`
and at the Forty-Four scale. Thus the unique positive critical point lies
strictly between the `k = 2` and `k = 1` intermediate fractions, confirming
that the next partial quotient is exactly `1` (not assumed from an approximate
expansion). All determinant, derivative-sign, and strict-improvement
certificates in this file are exact rational calculations.

The scale itself is strictly above the Forty-Four scale, as expected for this
convergent, while the leading coefficient strictly improves the Forty-Four walk
constant. The finite-horizon correction is a nonnegative quadratic for every
`n ≥ 2`. This is an explicit rational no-lot two-person lower bound, not a
claim about the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale63341912240437483097168889075034155764

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 63341912240437483097168889075034155764 / 57827654172526259452280473256970278461

/-- The `k = 2` intermediate fraction between the Forty-Four and Forty-Three
convergents, used to certify that the next partial quotient is exactly `1`. -/
noncomputable def k2Scale : ℝ := 112754939130411211324302028172954856871 / 102939008243503483673422083318406831663

/-- The leading coefficient at scale
`a = (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (33900627711640781249214347220485443045532032489348906460861435142192683014725069102369034466251018423892924101589458051998962173190568661586927606994485206836378417105021088752452899491209837641150807106004260334823909985759287201574862867003081547369582355728653228 / 54061617399312706894256908203857552577942022461332412510587124911228981775415155409235890192536185979942016295135331229594631840458279822941385223853178632950468746907241027391250695347466485608587130410412412557652461231366527699492223853643710199871837641332820525 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (33900627711640781249214347220485443045532032489348906460861435142192683014725069102369034466251018423892924101589458051998962173190568661586927606994485206836378417105021088752452899491209837641150807106004260334823909985759287201574862867003081547369582355728653228 / 216246469597250827577027632815430210311768089845329650042348499644915927101660621636943560770144743919768065180541324918378527361833119291765540895412714531801874987628964109565002781389865942434348521641649650230609844925466110797968895414574840799487350565331282100 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (14293706915503474615781133777460567853377857280815253628752372166224258440624068643442216056215841999758873047588308495114700284834140089384249213739466646682083129085154591015615502618862868899298383783085563305234133336369630161620640579192073484532634291427969512 / 54061617399312706894256908203857552577942022461332412510587124911228981775415155409235890192536185979942016295135331229594631840458279822941385223853178632950468746907241027391250695347466485608587130410412412557652461231366527699492223853643710199871837641332820525 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-5991867895075511103605521449219821856910055184940942382156818312533422742821025475708992671176850265642351167940768688193896090869824681708130046827654272242026557650007980212913561389103862685240409339573337604796531717278539153981521902884074671214297955757188352 / 10812323479862541378851381640771510515588404492266482502117424982245796355083031081847178038507237195988403259027066245918926368091655964588277044770635726590093749381448205478250139069493297121717426082082482511530492246273305539898444770728742039974367528266564105 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (1086693674239831579047871066842307968266583874502184861019450697819906276118582109034168978718561940266679753988772012318830527258526611976589475172988953903396755438310802425159587758494285237273843922726228289335544167066568281800433137625183147027256466211603712 / 2162464695972508275770276328154302103117680898453296500423484996449159271016606216369435607701447439197680651805413249183785273618331192917655408954127145318018749876289641095650027813898659424343485216416496502306098449254661107979688954145748407994873505653312821 : ℝ)

lemma scale_eq : scale = (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) := rfl

lemma k2Scale_eq : k2Scale = (112754939130411211324302028172954856871 / 102939008243503483673422083318406831663 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (33900627711640781249214347220485443045532032489348906460861435142192683014725069102369034466251018423892924101589458051998962173190568661586927606994485206836378417105021088752452899491209837641150807106004260334823909985759287201574862867003081547369582355728653228 / 54061617399312706894256908203857552577942022461332412510587124911228981775415155409235890192536185979942016295135331229594631840458279822941385223853178632950468746907241027391250695347466485608587130410412412557652461231366527699492223853643710199871837641332820525 : ℝ) := rfl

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
    leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Forty-Four)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is positive at the `k = 2` intermediate fraction,
so the critical point lies above that fraction. -/
lemma leadingDerivative_k2_pos :
    0 < leadingDerivative k2Scale := by
  rw [leadingDerivative, k2Scale_eq]
  norm_num

/-- The derivative is negative at the new scale and positive at the previous
(Forty-Four) scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 ∧
      0 < leadingDerivative (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) :=
  ⟨leadingDerivative_new_neg, leadingDerivative_prev_pos⟩

/-- The previous (Forty-Four) scale is strictly smaller than the new
(Forty-Five) scale, so the derivative signs bracket the critical point in
increasing order. -/
lemma prev_scale_lt_new_scale :
    (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) := by
  norm_num

lemma prev_lt_k2 :
    (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) < k2Scale := by
  rw [k2Scale_eq]
  norm_num

lemma k2_lt_new :
    k2Scale < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) := by
  rw [k2Scale_eq]
  norm_num

/-- The previous (Forty-Four) scale, the `k = 2` intermediate fraction, and the
new scale are strictly increasing. -/
lemma prev_lt_k2_lt_new :
    (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) < k2Scale ∧
      k2Scale < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) :=
  ⟨prev_lt_k2, k2_lt_new⟩

lemma k2_derivative_bracket :
    0 < leadingDerivative k2Scale ∧
      leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 :=
  ⟨leadingDerivative_k2_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Forty-Four and Forty-Three convergents. -/
lemma scale_recurrence_num :
    (63341912240437483097168889075034155764 : ℤ) = 1 * 49413026889973728227133139097920701107 + 13928885350463754870035749977113454657 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Forty-Four and Forty-Three convergents. -/
lemma scale_recurrence_den :
    (57827654172526259452280473256970278461 : ℤ) = 1 * 45111354070977224221141610061436553202 + 12716300101549035231138863195533725259 := by
  norm_num

/-- The new and Forty-Four continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (63341912240437483097168889075034155764 : ℤ) * 45111354070977224221141610061436553202 - 49413026889973728227133139097920701107 * 57827654172526259452280473256970278461 = 1 := by
  norm_num

/-- The new and Forty-Three continued-fraction scales have determinant `-1`. -/
lemma scale_determinant_fortyThree :
    (63341912240437483097168889075034155764 : ℤ) * 12716300101549035231138863195533725259 - 13928885350463754870035749977113454657 * 57827654172526259452280473256970278461 = -1 := by
  norm_num

/-- The `k = 2` intermediate fraction is the sum of the new and Forty-Four
convergents. -/
lemma k2_num_eq :
    (112754939130411211324302028172954856871 : ℤ) = 63341912240437483097168889075034155764 + 49413026889973728227133139097920701107 := by
  norm_num

lemma k2_den_eq :
    (102939008243503483673422083318406831663 : ℤ) = 57827654172526259452280473256970278461 + 45111354070977224221141610061436553202 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (63341912240437483097168889075034155764 : ℤ) = 1 * 49413026889973728227133139097920701107 + 13928885350463754870035749977113454657 ∧
      (57827654172526259452280473256970278461 : ℤ) = 1 * 45111354070977224221141610061436553202 + 12716300101549035231138863195533725259 ∧
      (63341912240437483097168889075034155764 : ℤ) * 45111354070977224221141610061436553202 - 49413026889973728227133139097920701107 * 57827654172526259452280473256970278461 = 1 ∧
      leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 ∧
      0 < leadingDerivative k2Scale ∧
      (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) < k2Scale ∧
      k2Scale < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) :=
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
    (hs : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Forty-Four) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every critical point of the leading polynomial has its square in the bracket
between the previous (Forty-Four) and new (Forty-Five) continued-fraction
scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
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
      s ^ 2 < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 := by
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
`49413026889973728227133139097920701107 / 45111354070977224221141610061436553202` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale49413026889973728227133139097920701107.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale49413026889973728227133139097920701107.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale49413026889973728227133139097920701107.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Forty-Four walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (49413026889973728227133139097920701107 / 45111354070977224221141610061436553202 : ℝ) <
      (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale49413026889973728227133139097920701107.walkConstant < walkConstant :=
  ⟨prev_scale_lt_new_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`49413026889973728227133139097920701107 / 45111354070977224221141610061436553202` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale49413026889973728227133139097920701107.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale49413026889973728227133139097920701107.policyConstant_eq,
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
    (33900627711640781249214347220485443045532032489348906460861435142192683014725069102369034466251018423892924101589458051998962173190568661586927606994485206836378417105021088752452899491209837641150807106004260334823909985759287201574862867003081547369582355728653228 / 54061617399312706894256908203857552577942022461332412510587124911228981775415155409235890192536185979942016295135331229594631840458279822941385223853178632950468746907241027391250695347466485608587130410412412557652461231366527699492223853643710199871837641332820525 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (33900627711640781249214347220485443045532032489348906460861435142192683014725069102369034466251018423892924101589458051998962173190568661586927606994485206836378417105021088752452899491209837641150807106004260334823909985759287201574862867003081547369582355728653228 / 216246469597250827577027632815430210311768089845329650042348499644915927101660621636943560770144743919768065180541324918378527361833119291765540895412714531801874987628964109565002781389865942434348521641649650230609844925466110797968895414574840799487350565331282100 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (33900627711640781249214347220485443045532032489348906460861435142192683014725069102369034466251018423892924101589458051998962173190568661586927606994485206836378417105021088752452899491209837641150807106004260334823909985759287201574862867003081547369582355728653228 / 216246469597250827577027632815430210311768089845329650042348499644915927101660621636943560770144743919768065180541324918378527361833119291765540895412714531801874987628964109565002781389865942434348521641649650230609844925466110797968895414574840799487350565331282100 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale63341912240437483097168889075034155764
