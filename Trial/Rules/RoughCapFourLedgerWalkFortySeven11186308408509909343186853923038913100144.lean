import Trial.Rules.RoughCapFourLedgerWalkFortySix556148324813473593004484251698193947219

/-!
# Scale Forty-Seven for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261) / sqrt n`.

This is the next continued-fraction convergent after the Forty-Six scale,
with exact partial quotient `20` from the Forty-Six and Forty-Five convergents:
`p = 20 * p(Forty-Six) + p(Forty-Five)` and
`q = 20 * q(Forty-Six) + q(Forty-Five)`, with determinant `1` against
Forty-Six and determinant `-20` against Forty-Five.  The derivative of the
leading polynomial is negative at the new scale (the `k = 20` intermediate
fraction) and positive at the previous Forty-Six scale.  It is also positive
at the `k = 21` intermediate fraction
`11742456733323382936191338174737107047363 / 10720211990647459556079373791718144677151`,
so the unique positive critical point lies strictly between the `k = 21` and
`k = 20` intermediate fractions.  This certifies that the next partial quotient
is exactly `20` without assuming decimal expansions.  Every determinant,
derivative-sign, ordering, and strict-improvement certificate in this file is
an exact rational calculation verified by Lean.

The finite-horizon correction numerator is a nonnegative quadratic in the
horizon `n` for every `n ≥ 2`, and the leading coefficient strictly improves
the Forty-Six walk constant.  This gives an explicit rational no-lot
two-person lower bound for every horizon; it is not a claim about the global
ledger constant or any optimality property.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261

/-- The `k = 21` intermediate fraction between the Forty-Six and Forty-Five
convergents, used to pin the next partial quotient at exactly `20`. -/
noncomputable def k21Scale : ℝ := 11742456733323382936191338174737107047363 / 10720211990647459556079373791718144677151

/-- The leading coefficient at scale
`a = (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (181625603055473901139777783350886114202323881661748318384606286272047919878963031115516888518749983415810139046074942006642364001815887540755073196167684835258675845728162924599021143924389174131695867098087518773900268507282753520589348843250032010937639698309566904611532249379968 / 289639883539172239839388234504368676564422893066546757975429619065152931894293857204631882979382892852553787022206798908882685736418611639100081020508210371418748457693858271611824065717749530433483947400882245923016856237444025496058082972866279194225606290251756290093765734335525 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (45406400763868475284944445837721528550580970415437079596151571568011979969740757778879222129687495853952534761518735501660591000453971885188768299041921208814668961432040731149755285981097293532923966774521879693475067126820688380147337210812508002734409924577391726152883062344992 / 289639883539172239839388234504368676564422893066546757975429619065152931894293857204631882979382892852553787022206798908882685736418611639100081020508210371418748457693858271611824065717749530433483947400882245923016856237444025496058082972866279194225606290251756290093765734335525 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (76579795527947338337562446519743690539080323213453875615309214155231597003648924218032653278021656190248753915938446051098367644545419547215956181210930449798887011454487543737119420266104426039846331337754979617021731140808640868570594305168567215215120660398577370397873569426432 / 289639883539172239839388234504368676564422893066546757975429619065152931894293857204631882979382892852553787022206798908882685736418611639100081020508210371418748457693858271611824065717749530433483947400882245923016856237444025496058082972866279194225606290251756290093765734335525 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-32101960740335519490409399440864534788773308191340389458665545894049623592840517273420721862331418106162543407418430563016700388585798939175499552307252537525429362198789571202879738561296784392361075630587329714797826080744851642427396425724884824444811891748026948876432579428352 / 57927976707834447967877646900873735312884578613309351595085923813030586378858771440926376595876578570510757404441359781776537147283722327820016204101642074283749691538771654322364813143549906086696789480176449184603371247488805099211616594573255838845121258050351258018753146867105 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (5822057207884820971607413272849501400593819086369115193068167885304092377891533682895316246499058347389945389386298190137860970107529800140658485941598093828784915420172943723875193007937108803917522074264549488417046101403352047737285959746321990558175336535448865905277027745792 / 11585595341566889593575529380174747062576915722661870319017184762606117275771754288185275319175315714102151480888271956355307429456744465564003240820328414856749938307754330864472962628709981217339357896035289836920674249497761019842323318914651167769024251610070251603750629373421 : ℝ)

lemma scale_eq : scale = (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) := rfl

lemma k21Scale_eq : k21Scale = (11742456733323382936191338174737107047363 / 10720211990647459556079373791718144677151 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (181625603055473901139777783350886114202323881661748318384606286272047919878963031115516888518749983415810139046074942006642364001815887540755073196167684835258675845728162924599021143924389174131695867098087518773900268507282753520589348843250032010937639698309566904611532249379968 / 289639883539172239839388234504368676564422893066546757975429619065152931894293857204631882979382892852553787022206798908882685736418611639100081020508210371418748457693858271611824065717749530433483947400882245923016856237444025496058082972866279194225606290251756290093765734335525 : ℝ) := rfl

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

/-- The leading polynomial is decreasing at the new (upper) continued-fraction
scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous Forty-Six
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the Forty-Five continued-fraction
scale. -/
lemma leadingDerivative_fortyFive_neg :
    leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the `k = 21` intermediate fraction,
so the critical point lies strictly above that fraction. -/
lemma leadingDerivative_k21_pos :
    0 < leadingDerivative k21Scale := by
  rw [leadingDerivative, k21Scale_eq]
  norm_num

/-- The derivative signs at the new and previous scales bracket a critical
point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ∧
      leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The Forty-Six and Forty-Seven scales are strictly increasing. -/
lemma prev_lt_new_scale :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) := by
  norm_num

/-- The new scale is strictly smaller than the Forty-Five scale. -/
lemma scale_lt_fortyFive_scale :
    (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) := by
  norm_num

/-- The Forty-Six scale, the `k = 21` intermediate fraction, the new scale,
and the Forty-Five scale are strictly increasing. -/
lemma prev_lt_k21_lt_new_lt_fortyFive :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < k21Scale ∧ k21Scale < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ∧
      (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [k21Scale_eq]; norm_num
  · rw [k21Scale_eq]; norm_num
  · norm_num

lemma k21_derivative_bracket :
    0 < leadingDerivative k21Scale ∧
      leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 :=
  ⟨leadingDerivative_k21_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient
`20`) from the Forty-Six and Forty-Five convergents. -/
lemma scale_recurrence_num :
    (11186308408509909343186853923038913100144 : ℤ) = 20 * 556148324813473593004484251698193947219 + 63341912240437483097168889075034155764 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient
`20`) from the Forty-Six and Forty-Five convergents. -/
lemma scale_recurrence_den :
    (10212479403196272256239988395600945896261 : ℤ) = 20 * 507732587451187299839385396117198780890 + 57827654172526259452280473256970278461 := by
  norm_num

/-- The new and Forty-Six continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (11186308408509909343186853923038913100144 : ℤ) * 507732587451187299839385396117198780890 - 556148324813473593004484251698193947219 * 10212479403196272256239988395600945896261 = 1 := by
  norm_num

/-- The new and Forty-Five continued-fraction scales have determinant `-20`. -/
lemma scale_determinant_fortyFive :
    (11186308408509909343186853923038913100144 : ℤ) * 57827654172526259452280473256970278461 - 63341912240437483097168889075034155764 * 10212479403196272256239988395600945896261 = -20 := by
  norm_num

/-- The `k = 21` intermediate fraction is the sum of the new and Forty-Six
convergents. -/
lemma k21_num_eq :
    (11742456733323382936191338174737107047363 : ℤ) = 11186308408509909343186853923038913100144 + 556148324813473593004484251698193947219 := by
  norm_num

lemma k21_den_eq :
    (10720211990647459556079373791718144677151 : ℤ) = 10212479403196272256239988395600945896261 + 507732587451187299839385396117198780890 := by
  norm_num

/-- Combined exact certificate for partial quotient `20`: recurrence,
determinants, derivative signs, and strict ordering. -/
theorem partial_quotient_twenty_certificate :
    (11186308408509909343186853923038913100144 : ℤ) = 20 * 556148324813473593004484251698193947219 + 63341912240437483097168889075034155764 ∧
      (10212479403196272256239988395600945896261 : ℤ) = 20 * 507732587451187299839385396117198780890 + 57827654172526259452280473256970278461 ∧
      (11186308408509909343186853923038913100144 : ℤ) * 507732587451187299839385396117198780890 - 556148324813473593004484251698193947219 * 10212479403196272256239988395600945896261 = 1 ∧
      (11186308408509909343186853923038913100144 : ℤ) * 57827654172526259452280473256970278461 - 63341912240437483097168889075034155764 * 10212479403196272256239988395600945896261 = -20 ∧
      0 < leadingDerivative (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ∧
      0 < leadingDerivative k21Scale ∧
      leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 ∧
      leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 ∧
      (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < k21Scale ∧
      k21Scale < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ∧
      (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    scale_determinant_fortyFive, leadingDerivative_prev_pos,
    leadingDerivative_k21_pos, leadingDerivative_new_neg,
    leadingDerivative_fortyFive_neg, prev_lt_k21_lt_new_lt_fortyFive.1,
    prev_lt_k21_lt_new_lt_fortyFive.2.1,
    prev_lt_k21_lt_new_lt_fortyFive.2.2⟩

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
`k = 21` intermediate fraction squared. -/
lemma leadingDerivative_pos_of_k21_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ k21Scale ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < k21Scale ^ 2
  · have hkSq : 0 < leadingDerivativeSq (k21Scale ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k21_pos
    exact hkSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = k21Scale ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k21_pos

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is negative at every scale with `s²` at least the
Forty-Five scale squared. -/
lemma leadingDerivative_neg_of_fortyFive_sq_le {s : ℝ}
    (hs : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 < s ^ 2
  · have h45Sq : leadingDerivativeSq ((63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_fortyFive_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans h45Sq
  · have heq : s ^ 2 = (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_fortyFive_neg

/-- Every critical point of the leading polynomial has its square bracketed by
the `k = 21` intermediate fraction and the new scale. -/
theorem critical_sq_bracket_k21 {s : ℝ} (hroot : leadingDerivative s = 0) :
    k21Scale ^ 2 < s ^ 2 ∧ s ^ 2 < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k21Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k21_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
    linarith

/-- Every critical point of the leading polynomial also has its square
bracketed by the Forty-Six and Forty-Five scales. -/
theorem critical_sq_bracket_prev {s : ℝ} (hroot : leadingDerivative s = 0) :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos : 0 < leadingDerivative s := by
      rw [leadingDerivative_eq_sq]
      by_cases hlt : s ^ 2 < (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2
      · have h46Sq : 0 < leadingDerivativeSq ((556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2) := by
          rw [← leadingDerivative_eq_sq]
          exact leadingDerivative_prev_pos
        exact h46Sq.trans (leadingDerivativeSq_strictAnti hlt)
      · have heq : s ^ 2 = (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2 :=
          le_antisymm hle' (le_of_not_gt hlt)
        rw [heq, ← leadingDerivative_eq_sq]
        exact leadingDerivative_prev_pos
    linarith
  · by_contra hle
    have hle' : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_fortyFive_sq_le hle'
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

/-- The rescaled eighth-moment minorant gives the leading-coefficient bound at
every horizon at least two. -/
theorem walkConstant_mul_sqrt_le_walk_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    walkConstant * Real.sqrt n ≤ walk n 0 := by
  set r := Real.sqrt (n : ℝ) with hrdef
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := Real.sqrt_pos.2 hnpos
  have hr2 : r ^ 2 = (n : ℝ) := by
    rw [hrdef, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h := momentPoly_le_walk (a := scale / r) (div_pos (by rw [scale_eq]; norm_num) hr) n 0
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

/-- The new convergent strictly improves the previous Forty-Six walk
constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `20`, and the new
scale strictly improves the Forty-Six walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219.walkConstant <
        walkConstant :=
  ⟨prev_lt_new_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous Forty-Six
one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219.policyConstant_eq,
      policyConstant_eq]
  have h := prev_walkConstant_lt_walkConstant
  linarith

/-- **A further improved explicit two-person lower bound for every no-lot
rule.** For every policy and every horizon, some valid play of exactly `n`
choices leaves one person short by at least `policyConstant * G * sqrt n`. -/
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
    (181625603055473901139777783350886114202323881661748318384606286272047919878963031115516888518749983415810139046074942006642364001815887540755073196167684835258675845728162924599021143924389174131695867098087518773900268507282753520589348843250032010937639698309566904611532249379968 / 289639883539172239839388234504368676564422893066546757975429619065152931894293857204631882979382892852553787022206798908882685736418611639100081020508210371418748457693858271611824065717749530433483947400882245923016856237444025496058082972866279194225606290251756290093765734335525 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (45406400763868475284944445837721528550580970415437079596151571568011979969740757778879222129687495853952534761518735501660591000453971885188768299041921208814668961432040731149755285981097293532923966774521879693475067126820688380147337210812508002734409924577391726152883062344992 / 289639883539172239839388234504368676564422893066546757975429619065152931894293857204631882979382892852553787022206798908882685736418611639100081020508210371418748457693858271611824065717749530433483947400882245923016856237444025496058082972866279194225606290251756290093765734335525 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (45406400763868475284944445837721528550580970415437079596151571568011979969740757778879222129687495853952534761518735501660591000453971885188768299041921208814668961432040731149755285981097293532923966774521879693475067126820688380147337210812508002734409924577391726152883062344992 / 289639883539172239839388234504368676564422893066546757975429619065152931894293857204631882979382892852553787022206798908882685736418611639100081020508210371418748457693858271611824065717749530433483947400882245923016856237444025496058082972866279194225606290251756290093765734335525 : ℝ) := by
  norm_num

/-- The literal walk constant is strictly greater than `3 / 5`. -/
theorem three_fifths_lt_explicit_walkConstant :
    (3 / 5 : ℝ) <
      (181625603055473901139777783350886114202323881661748318384606286272047919878963031115516888518749983415810139046074942006642364001815887540755073196167684835258675845728162924599021143924389174131695867098087518773900268507282753520589348843250032010937639698309566904611532249379968 / 289639883539172239839388234504368676564422893066546757975429619065152931894293857204631882979382892852553787022206798908882685736418611639100081020508210371418748457693858271611824065717749530433483947400882245923016856237444025496058082972866279194225606290251756290093765734335525 : ℝ) := by
  norm_num

/-- Complete exact verification package for the Forty-Seven scale: partial
quotient `20` certificate, strict improvement of the walk constant and
policy constant, finite-horizon lower bound, and explicit rational bounds. -/
theorem scale_forty_seven_verification :
    ((11186308408509909343186853923038913100144 : ℤ) = 20 * 556148324813473593004484251698193947219 + 63341912240437483097168889075034155764 ∧
      (10212479403196272256239988395600945896261 : ℤ) = 20 * 507732587451187299839385396117198780890 + 57827654172526259452280473256970278461 ∧
      (11186308408509909343186853923038913100144 : ℤ) * 507732587451187299839385396117198780890 - 556148324813473593004484251698193947219 * 10212479403196272256239988395600945896261 = 1 ∧
      (11186308408509909343186853923038913100144 : ℤ) * 57827654172526259452280473256970278461 - 63341912240437483097168889075034155764 * 10212479403196272256239988395600945896261 = -20 ∧
      0 < leadingDerivative (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ∧
      0 < leadingDerivative k21Scale ∧
      leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 ∧
      leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 ∧
      (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < k21Scale ∧
      k21Scale < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ∧
      (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ)) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219.walkConstant <
        walkConstant ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219.policyConstant <
        policyConstant ∧
      (∀ n : ℕ, walkConstant * Real.sqrt n ≤ walk n 0) :=
  ⟨partial_quotient_twenty_certificate, prev_walkConstant_lt_walkConstant,
    prev_policyConstant_lt_policyConstant, walkConstant_mul_sqrt_le_walk⟩

end SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144
