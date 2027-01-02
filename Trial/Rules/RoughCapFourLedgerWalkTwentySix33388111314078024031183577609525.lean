import Trial.Rules.RoughCapFourLedgerWalkTwentyFive9872004663857588930525899992629

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (33388111314078024031183577609525 / 30481494578430493547390683730394) / sqrt n`.
This is the true next continued-fraction convergent after Twenty-Five and
Twenty-Four: its partial quotient is `3`, so it is
`3 * p(Twenty-Five) + p(Twenty-Four)` over the corresponding denominator.
The new (lower) scale and the Twenty-Five (upper) scale bracket the unique
positive critical point of the leading polynomial: the derivative is positive
at the new scale and negative at the Twenty-Five scale.

(The intermediate fraction `(p25 + p24) / (q25 + q24)` with partial quotient
`1` is not the next convergent: its leading-polynomial value is strictly below
the Twenty-Five walk constant, so it is not used here.)

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Twenty-Five walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale33388111314078024031183577609525

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 33388111314078024031183577609525 / 30481494578430493547390683730394

/-- The leading coefficient at scale
`a = (9872004663857588930525899992629 / 9012592949896394520694626287293) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (5233005734272909696657390151108765795879058310862345676331898686750065313732456419433583423654700431092648401569110978029779521892380378152024475650256082708854876945787961073274483582813502133247359286822942429742812936537 / 8345118452114318934634860090662268472984628085429305848527592314205753271376691457589521140329925150754878016372428847971307910904850637411704551728862680492598764962360859788322777613320222748963738449809855654614069542912 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (5233005734272909696657390151108765795879058310862345676331898686750065313732456419433583423654700431092648401569110978029779521892380378152024475650256082708854876945787961073274483582813502133247359286822942429742812936537 / 33380473808457275738539440362649073891938512341717223394110369256823013085506765830358084561319700603019512065489715391885231643619402549646818206915450721970395059849443439153291110453280890995854953799239422618456278171648 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (551605201009018230186238201261426193410150297148267962030639185110749825484567828145279234583748269498361940689525693617191824648889642525531937004251812371914099200824619575571963022695104738645369801202263322062815369375 / 2086279613028579733658715022665567118246157021357326462131898078551438317844172864397380285082481287688719504093107211992826977726212659352926137932215670123149691240590214947080694403330055687240934612452463913653517385728 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-1156154073334793646436737299649119144039915060360114993076807847026875372120767978761548076077003300361511106323646825826899697981716436890736720482714683445463231913626280618783907646400958306901673847301790558937580078125 / 2086279613028579733658715022665567118246157021357326462131898078551438317844172864397380285082481287688719504093107211992826977726212659352926137932215670123149691240590214947080694403330055687240934612452463913653517385728 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (786306544933244036862647906138290577392777783252875389591650058368117194735858213601853592952711879692211186113135349912808380463084968472457357715918648066146254355302072663330212374504482650674458857184252270733642578125 / 1564709709771434800244036266999175338684617766017994846598923558913578738383129648298035213811860965766539628069830408994620233294659494514694603449161752592362268430442661210310520802497541765430700959339347935240138039296 : ℝ)

lemma scale_eq : scale = (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (5233005734272909696657390151108765795879058310862345676331898686750065313732456419433583423654700431092648401569110978029779521892380378152024475650256082708854876945787961073274483582813502133247359286822942429742812936537 / 8345118452114318934634860090662268472984628085429305848527592314205753271376691457589521140329925150754878016372428847971307910904850637411704551728862680492598764962360859788322777613320222748963738449809855654614069542912 : ℝ) := rfl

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

/-- The leading polynomial is increasing at the new continued-fraction scale. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous (Twenty-Five) scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from negative to positive across the two scales
(in the Twenty-Five to new order), so they bracket a critical point of the
leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ∧
      leadingDerivative (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 3)
from the two preceding convergents Twenty-Five and Twenty-Four. -/
lemma scale_recurrence_num :
    (33388111314078024031183577609525 : ℤ) = 3 * 9872004663857588930525899992629 + 3772097322505257239605877631638 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 3)
from the two preceding convergents Twenty-Five and Twenty-Four. -/
lemma scale_recurrence_den :
    (30481494578430493547390683730394 : ℤ) = 3 * 9012592949896394520694626287293 + 3443715728741309985306804868515 := by
  norm_num

/-- The new and Twenty-Five continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (33388111314078024031183577609525 : ℤ) * 9012592949896394520694626287293 - 9872004663857588930525899992629 * 30481494578430493547390683730394 = -1 := by
  norm_num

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
    (hs : s ^ 2 ≤ (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
Twenty-Five scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the new (lower) and Twenty-Five (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_prev_sq_le hle'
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
`9872004663857588930525899992629 / 9012592949896394520694626287293` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629.scale_eq,
      scale_eq]
  norm_num


/-- The intermediate mediant fraction supplied as a candidate next scale. -/
noncomputable def mediantScale : ℝ :=
  13644101986362846170131777624267 / 12456308678637704506001431155808

/-- Leading-polynomial value at the intermediate mediant fraction. -/
noncomputable def mediantWalkConstant : ℝ :=
  746937396852421786679659847029496238485848619368000155513253900321690227837317457512552167810893083928119265921226422409661161087433933061102467309295071985952878448799975399917951041588762300381222850027913185213035235389 / 1191147376778759170968530144814489858890234797978613382536064757522595417161701419617777943076231773140985504318367916191087919745807076714060967045112992037021173256793371979404511824550180646301701825240534804742746931200

lemma mediantScale_eq :
    mediantScale = (13644101986362846170131777624267 / 12456308678637704506001431155808 : ℝ) := rfl

lemma mediantWalkConstant_eq :
    mediantWalkConstant = (746937396852421786679659847029496238485848619368000155513253900321690227837317457512552167810893083928119265921226422409661161087433933061102467309295071985952878448799975399917951041588762300381222850027913185213035235389 / 1191147376778759170968530144814489858890234797978613382536064757522595417161701419617777943076231773140985504318367916191087919745807076714060967045112992037021173256793371979404511824550180646301701825240534804742746931200 : ℝ) := rfl

lemma mediantWalkConstant_eq_leadingPolynomial :
    mediantWalkConstant =
      (24 / 25 : ℝ) * mediantScale - (111 / 200 : ℝ) * mediantScale ^ 3 +
        (81 / 256 : ℝ) * mediantScale ^ 5 - (105 / 1024 : ℝ) * mediantScale ^ 7 := by
  rw [mediantWalkConstant_eq, mediantScale_eq]
  norm_num

/-- The mediant fraction is strictly worse than the Twenty-Five walk constant,
so it cannot serve as the Twenty-Six extension. -/
theorem mediant_walkConstant_lt_prev :
    mediantWalkConstant <
      SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629.walkConstant := by
  rw [mediantWalkConstant_eq,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629.walkConstant_eq]
  norm_num

/-- In particular the mediant value is strictly below the new walk constant. -/
theorem mediant_walkConstant_lt_walkConstant : mediantWalkConstant < walkConstant :=
  mediant_walkConstant_lt_prev.trans prev_walkConstant_lt_walkConstant

/-- The induced policy constant strictly improves the previous
`9872004663857588930525899992629 / 9012592949896394520694626287293` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629.policyConstant_eq,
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
    (5233005734272909696657390151108765795879058310862345676331898686750065313732456419433583423654700431092648401569110978029779521892380378152024475650256082708854876945787961073274483582813502133247359286822942429742812936537 / 8345118452114318934634860090662268472984628085429305848527592314205753271376691457589521140329925150754878016372428847971307910904850637411704551728862680492598764962360859788322777613320222748963738449809855654614069542912 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (5233005734272909696657390151108765795879058310862345676331898686750065313732456419433583423654700431092648401569110978029779521892380378152024475650256082708854876945787961073274483582813502133247359286822942429742812936537 / 33380473808457275738539440362649073891938512341717223394110369256823013085506765830358084561319700603019512065489715391885231643619402549646818206915450721970395059849443439153291110453280890995854953799239422618456278171648 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (5233005734272909696657390151108765795879058310862345676331898686750065313732456419433583423654700431092648401569110978029779521892380378152024475650256082708854876945787961073274483582813502133247359286822942429742812936537 / 33380473808457275738539440362649073891938512341717223394110369256823013085506765830358084561319700603019512065489715391885231643619402549646818206915450721970395059849443439153291110453280890995854953799239422618456278171648 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale33388111314078024031183577609525
