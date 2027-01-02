import Trial.Rules.RoughCapFourLedgerWalkEighteen238006461749690587516230323366

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (322758126719600537753090751851 / 294660275844942794484668145770) / sqrt n`.
This convergent has partial quotient `1` from the Eighteen and Seventeen
convergents.  The new (upper) scale and the Eighteen (lower) scale bracket the
unique positive critical point of the leading polynomial: the derivative is
positive at Eighteen and negative at the new scale.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Eighteen walk constant
`358501341191886553859016515190717552152715946698152487794447542348519052888063748112324563697388371501893177433113097040670209726773620104267098242568835994300380460028513021595711163611385838555388725635297 / 571705117365751347088439985131553657627977777296835517980705734238524572990370754843740881619091836191482861868384592695293926668102720247598608081306395886766160589459964286476517833128483584908346091929775`.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale322758126719600537753090751851

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 322758126719600537753090751851 / 294660275844942794484668145770

/-- The exact leading coefficient at scale
`a = (322758126719600537753090751851 / 294660275844942794484668145770) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (3538357866427489518662625853735577743654937110642186393860166060577014190443345930589767530001762857108678020919701652234151390372710756885149190879006860059587508422293609948721054361879800773108079181606887 / 5642649181123171635246396397960297358247068294793983841126067686059383730649028024723625188614457227007202934989632016806208541920308871866934849832363513192546687971429238702605488079703630961503188992000000 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (3538357866427489518662625853735577743654937110642186393860166060577014190443345930589767530001762857108678020919701652234151390372710756885149190879006860059587508422293609948721054361879800773108079181606887 / 22570596724492686540985585591841189432988273179175935364504270744237534922596112098894500754457828908028811739958528067224834167681235487467739399329454052770186751885716954810421952318814523846012755968000000 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (372974290734990418231888238086466161929976411627277485548364900148175549118473107280406401178215677237987172329452905654438337574343108875740280445786079688465202102426834986370963591441138876813572368389793 / 1410662295280792908811599099490074339561767073698495960281516921514845932662257006180906297153614306751800733747408004201552135480077217966733712458090878298136671992857309675651372019925907740375797248000000 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-558390758842967658158640352270291803167978853033003976681621157089476032930557122983758264540356213471295733535080400697189694421488575566925879557940574336566147231213013535808740654002368792755339682535913 / 1007615925200566363436856499635767385401262195498925685915369229653461380473040718700647355109724504822714809819577145858251525342912298547666937470064913070097622852040935482608122871375648385982712320000000 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (6202820657244370628094573468452800849918738383358797887513100142852498114767278673704156822156759293043116778916697799578305853657704056965476780653793096992269615204522313766142812089838481153821334544427667 / 12343295083706937952101492120538150471165461894861839652463273063254901910794748804082930100094125184078256420289820036763581185450675657208919984008295185108695879937501459661949505174351692728288225920000000 : ℝ)

lemma scale_eq : scale = (322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (3538357866427489518662625853735577743654937110642186393860166060577014190443345930589767530001762857108678020919701652234151390372710756885149190879006860059587508422293609948721054361879800773108079181606887 / 5642649181123171635246396397960297358247068294793983841126067686059383730649028024723625188614457227007202934989632016806208541920308871866934849832363513192546687971429238702605488079703630961503188992000000 : ℝ) := rfl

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

/-- The leading polynomial is decreasing at the new continued-fraction scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (238006461749690587516230323366 / 217286704396353525885891940471 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (238006461749690587516230323366 / 217286704396353525885891940471 : ℝ) ∧
      leadingDerivative (322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (322758126719600537753090751851 : ℤ) = 1 * 238006461749690587516230323366 + 84751664969909950236860428485 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (294660275844942794484668145770 : ℤ) = 1 * 217286704396353525885891940471 + 77373571448589268598776205299 := by
  norm_num

/-- The new and Eighteen continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (322758126719600537753090751851 : ℤ) * 217286704396353525885891940471 - 238006461749690587516230323366 * 294660275844942794484668145770 = 1 := by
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

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) ^ 2 := le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
Eighteen scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_ge {s : ℝ}
    (hs : s ^ 2 ≤ (238006461749690587516230323366 / 217286704396353525885891940471 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (238006461749690587516230323366 / 217286704396353525885891940471 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((238006461749690587516230323366 / 217286704396353525885891940471 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (238006461749690587516230323366 / 217286704396353525885891940471 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every positive critical point of the leading polynomial has its square in
the bracket between the two consecutive continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (238006461749690587516230323366 / 217286704396353525885891940471 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (238006461749690587516230323366 / 217286704396353525885891940471 : ℝ) ^ 2 :=
      le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_ge hle'
    linarith
  · by_contra hle
    have hle' : (322758126719600537753090751851 / 294660275844942794484668145770 : ℝ) ^ 2 ≤ s ^ 2 :=
      le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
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
`238006461749690587516230323366 / 217286704396353525885891940471` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale238006461749690587516230323366.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale238006461749690587516230323366.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale238006461749690587516230323366.scale_eq,
      scale_eq]
  norm_num

/-- The induced policy constant strictly improves the previous
`238006461749690587516230323366 / 217286704396353525885891940471` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale238006461749690587516230323366.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale238006461749690587516230323366.policyConstant_eq,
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
    (3538357866427489518662625853735577743654937110642186393860166060577014190443345930589767530001762857108678020919701652234151390372710756885149190879006860059587508422293609948721054361879800773108079181606887 / 5642649181123171635246396397960297358247068294793983841126067686059383730649028024723625188614457227007202934989632016806208541920308871866934849832363513192546687971429238702605488079703630961503188992000000 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (3538357866427489518662625853735577743654937110642186393860166060577014190443345930589767530001762857108678020919701652234151390372710756885149190879006860059587508422293609948721054361879800773108079181606887 / 22570596724492686540985585591841189432988273179175935364504270744237534922596112098894500754457828908028811739958528067224834167681235487467739399329454052770186751885716954810421952318814523846012755968000000 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (3538357866427489518662625853735577743654937110642186393860166060577014190443345930589767530001762857108678020919701652234151390372710756885149190879006860059587508422293609948721054361879800773108079181606887 / 22570596724492686540985585591841189432988273179175935364504270744237534922596112098894500754457828908028811739958528067224834167681235487467739399329454052770186751885716954810421952318814523846012755968000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale322758126719600537753090751851
