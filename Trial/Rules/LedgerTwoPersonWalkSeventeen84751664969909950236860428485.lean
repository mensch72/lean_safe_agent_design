import Trial.Rules.LedgerTwoPersonWalkSixteen68503131809870687042509466396

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (84751664969909950236860428485 / 77373571448589268598776205299) / sqrt n`.
This convergent has partial quotient `1` from the Sixteen and Fifteen
convergents.  The new (upper) scale and the Sixteen (lower) scale bracket the
unique positive critical point of the leading polynomial: the derivative is
negative at the new scale and positive at Sixteen.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Sixteen constant
`68503131809870687042509466396 / 62539561499174988688339529873`.  This is an explicit rational no-lot two-person lower bound,
not a claim about the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale84751664969909950236860428485

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 84751664969909950236860428485 / 77373571448589268598776205299

/-- The exact leading coefficient at scale
`a = (84751664969909950236860428485 / 77373571448589268598776205299) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  53301222752111949707239473967667441091152592669101528899091948545538776289070263242832567976749030091952520152648773073101961334515677590090418599636075222861757988801653455360739729265979732890365039057147 / 84999910203749777271259948145534011861388589082853690096916767641471850201545002920340303511159996021796583088957388904375860144094796690082241019690296249101299921468070442223071393700050962001502961146880

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  53301222752111949707239473967667441091152592669101528899091948545538776289070263242832567976749030091952520152648773073101961334515677590090418599636075222861757988801653455360739729265979732890365039057147 / 339999640814999109085039792582136047445554356331414760387667070565887400806180011681361214044639984087186332355829555617503440576379186760328964078761184996405199685872281768892285574800203848006011844587520

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (53301222752111949707239473967667441091152592669101528899091948545538776289070263242832567976749030091952520152648773073101961334515677590090418599636075222861757988801653455360739729265979732890365039057147 / 84999910203749777271259948145534011861388589082853690096916767641471850201545002920340303511159996021796583088957388904375860144094796690082241019690296249101299921468070442223071393700050962001502961146880 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  norm_num

lemma correctionA_eq : correctionA =
    (1123684290947572127917119586160315633553412062437615094011267453168237849891785302202189191615070023283243231017926140103845679117122071914203068365489077810965746458939331672200034783875421730650661519195 / 4249995510187488863562997407276700593069429454142684504845838382073592510077250146017015175557999801089829154447869445218793007204739834504112050984514812455064996073403522111153569685002548100075148057344 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-2355221030811337438726119390643351483270456286215865452521370507715768564495531866576586517709847816312278597157245091340301386682341737046540512574017414819675832491270425726555347926574025155098471094375 / 4249995510187488863562997407276700593069429454142684504845838382073592510077250146017015175557999801089829154447869445218793007204739834504112050984514812455064996073403522111153569685002548100075148057344 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (533932790332955425073231826921465025570382922391946167778035035373328798632431860495339911859399514971446096520279311491718075483171965973934308246907515682998625926247931163142100465179936350744806328125 / 1062498877546872215890749351819175148267357363535671126211459595518398127519312536504253793889499950272457288611967361304698251801184958626028012746128703113766249018350880527788392421250637025018787014336 : ℝ) := by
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
    leadingDerivative (84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (68503131809870687042509466396 / 62539561499174988688339529873 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (68503131809870687042509466396 / 62539561499174988688339529873 : ℝ) ∧
      leadingDerivative (84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (84751664969909950236860428485 : ℤ) = 1 * 68503131809870687042509466396 + 16248533160039263194350962089 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (77373571448589268598776205299 : ℤ) = 1 * 62539561499174988688339529873 + 14834009949414279910436675426 := by
  norm_num

/-- The new and Sixteen continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (84751664969909950236860428485 : ℤ) * 62539561499174988688339529873 - 68503131809870687042509466396 * 77373571448589268598776205299 = 1 := by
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
previous (Sixteen) scale squared. -/
lemma leadingDerivative_pos_of_sq_le_prev {s : ℝ}
    (hs : s ^ 2 ≤ (68503131809870687042509466396 / 62539561499174988688339529873 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (68503131809870687042509466396 / 62539561499174988688339529873 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((68503131809870687042509466396 / 62539561499174988688339529873 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (68503131809870687042509466396 / 62539561499174988688339529873 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- Every positive critical point of the leading polynomial has its square in
the bracket between the two consecutive continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (68503131809870687042509466396 / 62539561499174988688339529873 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (68503131809870687042509466396 / 62539561499174988688339529873 : ℝ) ^ 2 :=
      le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_sq_le_prev hle'
    linarith
  · by_contra hle
    have hle' : (84751664969909950236860428485 / 77373571448589268598776205299 : ℝ) ^ 2 ≤ s ^ 2 :=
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
    rw [correctionA, scale_eq]
    norm_num
  have hlin : 0 ≤ 4 * correctionA + correctionB := by
    rw [correctionA, correctionB, scale_eq]
    norm_num
  have hconst : 0 ≤ 4 * correctionA + 2 * correctionB + correctionC := by
    rw [correctionA, correctionB, correctionC, scale_eq]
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
    rw [walkConstant_eq_leadingPolynomial]
    simp only [correctionA, correctionB, correctionC]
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
`68503131809870687042509466396/62539561499174988688339529873` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale68503131809870687042509466396.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale68503131809870687042509466396.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale68503131809870687042509466396.scale_eq,
      scale_eq]
  norm_num

/-- The induced policy constant strictly improves the previous
`68503131809870687042509466396/62539561499174988688339529873` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale68503131809870687042509466396.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale68503131809870687042509466396.policyConstant_eq,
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
    (53301222752111949707239473967667441091152592669101528899091948545538776289070263242832567976749030091952520152648773073101961334515677590090418599636075222861757988801653455360739729265979732890365039057147 / 84999910203749777271259948145534011861388589082853690096916767641471850201545002920340303511159996021796583088957388904375860144094796690082241019690296249101299921468070442223071393700050962001502961146880 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (53301222752111949707239473967667441091152592669101528899091948545538776289070263242832567976749030091952520152648773073101961334515677590090418599636075222861757988801653455360739729265979732890365039057147 / 339999640814999109085039792582136047445554356331414760387667070565887400806180011681361214044639984087186332355829555617503440576379186760328964078761184996405199685872281768892285574800203848006011844587520 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (53301222752111949707239473967667441091152592669101528899091948545538776289070263242832567976749030091952520152648773073101961334515677590090418599636075222861757988801653455360739729265979732890365039057147 / 339999640814999109085039792582136047445554356331414760387667070565887400806180011681361214044639984087186332355829555617503440576379186760328964078761184996405199685872281768892285574800203848006011844587520 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale84751664969909950236860428485
