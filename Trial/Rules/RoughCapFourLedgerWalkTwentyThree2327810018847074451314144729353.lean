import Trial.Rules.RoughCapFourLedgerWalkTwentyTwo1444287303658182788291732902285

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (2327810018847074451314144729353 / 2125161492413774550081016550263) / sqrt n`.
This convergent has partial quotient `1` from the Twenty-Two and Twenty-One
convergents.  The new (upper) scale and the Twenty-Two (lower) scale bracket
the unique positive critical point of the leading polynomial: the derivative
is positive at Twenty-Two and negative at the new scale.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Twenty-Two walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/


namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale2327810018847074451314144729353

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 2327810018847074451314144729353 / 2125161492413774550081016550263

/-- The leading coefficient at scale
`a = (2327810018847074451314144729353 / 2125161492413774550081016550263) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (3142695011494567201166719783952084631883819599952111630245781691314027592254177770676614619883019475519673410651985470049489509944282869871784550163279735297116047772272955542147771555279114029315278067657537358834251 / 5011682283859541764067062587914917673906646696889248283749427274416445216338113846177321688727585703750335358106269715757562530813329676987096712042736323282860491548502829658379542426460437920508284383204672045235200 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (3142695011494567201166719783952084631883819599952111630245781691314027592254177770676614619883019475519673410651985470049489509944282869871784550163279735297116047772272955542147771555279114029315278067657537358834251 / 20046729135438167056268250351659670695626586787556993134997709097665780865352455384709286754910342815001341432425078863030250123253318707948386848170945293131441966194011318633518169705841751682033137532818688180940800 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (331267917818622701983488949579061577647953701600017837742359075826473582089364311026305253625363676711969457000974565275805830532105557295307374116982620289176638187501937782992594257703226598910778288255275296556471 / 1252920570964885441016765646978729418476661674222312070937356818604111304084528461544330422181896425937583839526567428939390632703332419246774178010684080820715122887125707414594885606615109480127071095801168011308800 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-138866258639528189247408228174051291451572420576734933439671558860508650735758427618584104055289770831250763542744099788276864613185636676135484452470241328521511833491908220005752868663175306061928192316913952957751 / 250584114192977088203353129395745883695332334844462414187471363720822260816905692308866084436379285187516767905313485787878126540666483849354835602136816164143024577425141482918977121323021896025414219160233602261760 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (6296245489363625977602136387218165096484215550514351651430914482544388040007040434476665245395609371681564253366959803414139252053581948376542132886691253773469716514040918990521668060619268674869105894617611051529 / 12529205709648854410167656469787294184766616742223120709373568186041113040845284615443304221818964259375838395265674289393906327033324192467741780106840808207151228871257074145948856066151094801270710958011680113088 : ℝ)

lemma scale_eq : scale = (2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (3142695011494567201166719783952084631883819599952111630245781691314027592254177770676614619883019475519673410651985470049489509944282869871784550163279735297116047772272955542147771555279114029315278067657537358834251 / 5011682283859541764067062587914917673906646696889248283749427274416445216338113846177321688727585703750335358106269715757562530813329676987096712042736323282860491548502829658379542426460437920508284383204672045235200 : ℝ) := rfl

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
    leadingDerivative (2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (1444287303658182788291732902285 / 1318554236327535435225788318252 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (1444287303658182788291732902285 / 1318554236327535435225788318252 : ℝ) ∧
      leadingDerivative (2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (2327810018847074451314144729353 : ℤ) = 1 * 1444287303658182788291732902285 + 883522715188891663022411827068 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (2125161492413774550081016550263 : ℤ) = 1 * 1318554236327535435225788318252 + 806607256086239114855228232011 := by
  norm_num

/-- The new and Twenty-Two continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (2327810018847074451314144729353 : ℤ) * 1318554236327535435225788318252 - 1444287303658182788291732902285 * 2125161492413774550081016550263 = 1 := by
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
Twenty-Two scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (1444287303658182788291732902285 / 1318554236327535435225788318252 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (1444287303658182788291732902285 / 1318554236327535435225788318252 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((1444287303658182788291732902285 / 1318554236327535435225788318252 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (1444287303658182788291732902285 / 1318554236327535435225788318252 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the two consecutive continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (1444287303658182788291732902285 / 1318554236327535435225788318252 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (1444287303658182788291732902285 / 1318554236327535435225788318252 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (2327810018847074451314144729353 / 2125161492413774550081016550263 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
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
`1444287303658182788291732902285 / 1318554236327535435225788318252` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1444287303658182788291732902285.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1444287303658182788291732902285.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale1444287303658182788291732902285.scale_eq,
      scale_eq]
  norm_num

/-- The induced policy constant strictly improves the previous
`1444287303658182788291732902285 / 1318554236327535435225788318252` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1444287303658182788291732902285.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1444287303658182788291732902285.policyConstant_eq,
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
    (3142695011494567201166719783952084631883819599952111630245781691314027592254177770676614619883019475519673410651985470049489509944282869871784550163279735297116047772272955542147771555279114029315278067657537358834251 / 5011682283859541764067062587914917673906646696889248283749427274416445216338113846177321688727585703750335358106269715757562530813329676987096712042736323282860491548502829658379542426460437920508284383204672045235200 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (3142695011494567201166719783952084631883819599952111630245781691314027592254177770676614619883019475519673410651985470049489509944282869871784550163279735297116047772272955542147771555279114029315278067657537358834251 / 20046729135438167056268250351659670695626586787556993134997709097665780865352455384709286754910342815001341432425078863030250123253318707948386848170945293131441966194011318633518169705841751682033137532818688180940800 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (3142695011494567201166719783952084631883819599952111630245781691314027592254177770676614619883019475519673410651985470049489509944282869871784550163279735297116047772272955542147771555279114029315278067657537358834251 / 20046729135438167056268250351659670695626586787556993134997709097665780865352455384709286754910342815001341432425078863030250123253318707948386848170945293131441966194011318633518169705841751682033137532818688180940800 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale2327810018847074451314144729353
