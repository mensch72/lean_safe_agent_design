import Trial.Rules.LedgerTwoPersonWalkEight1726127110446980576306508

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (6988042845780746035653533 / 6379695698081978613367382) / sqrt n`.  This is the next
continued-fraction convergent after
`1726127110446980576306508 / 1575858354604998587934835` to the maximizer of the leading
polynomial (partial quotient 4).  Its finite-horizon correction is a nonnegative
quadratic for every `n ≥ 2`, and its leading coefficient strictly improves the
`1726127110446980576306508 / 1575858354604998587934835` constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale6988042845780746035653533

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 6988042845780746035653533 / 6379695698081978613367382

/-- The exact leading coefficient at scale
`a = (6988042845780746035653533 / 6379695698081978613367382) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 11011328356730084602905578620899828314765406490035925327324939333408306006941932302519559957552831289827322406576725549829034051264445168420547188265225551595171414247633489100800

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 44045313426920338411622314483599313259061625960143701309299757333633224027767729210078239830211325159309289626306902199316136205057780673682188753060902206380685656990533956403200

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (6988042845780746035653533 / 6379695698081978613367382 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 11011328356730084602905578620899828314765406490035925327324939333408306006941932302519559957552831289827322406576725549829034051264445168420547188265225551595171414247633489100800 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  norm_num

lemma correctionA_eq : correctionA =
    (727839398139581361250806857452217496875903917285993078869513572661628938672360225161576183413339303942039903368197521860841021934869082221473572748792551259166086016145642861741 / 2752832089182521150726394655224957078691351622508981331831234833352076501735483075629889989388207822456830601644181387457258512816111292105136797066306387898792853561908372275200 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-305107523770017523835464919478545766095348216347017996164542140017485443149420707265454523760956103838380525644559120599388573832379379821934733862268474287666568249134064954571 / 550566417836504230145278931044991415738270324501796266366246966670415300347096615125977997877641564491366120328836277491451702563222258421027359413261277579758570712381674455040 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (13833683496107798718224692704234081382361250543874233494380128505170128460474823831745158446680436506177130039955427678328789813086565811740351513059419459805806555570322019109 / 27528320891825211507263946552249570786913516225089813318312348333520765017354830756298899893882078224568306016441813874572585128161112921051367970663063878987928535619083722752 : ℝ) := by
  rw [correctionC, scale_eq]
  norm_num

/-- The registered walk constant is exactly the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The derivative of the leading polynomial. -/
noncomputable def leadingDerivative (s : ℝ) : ℝ :=
  (24 / 25 : ℝ) - (333 / 200 : ℝ) * s ^ 2 + (405 / 256 : ℝ) * s ^ 4 -
    (735 / 1024 : ℝ) * s ^ 6

/-- The leading polynomial is decreasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (1726127110446980576306508 / 1575858354604998587934835 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the new continued-fraction scale, so
the two scales bracket a critical point of the leading polynomial. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (6988042845780746035653533 / 6379695698081978613367382 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from negative to positive across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (1726127110446980576306508 / 1575858354604998587934835 : ℝ) < 0 ∧
      0 < leadingDerivative (6988042845780746035653533 / 6379695698081978613367382 : ℝ) :=
  ⟨leadingDerivative_prev_neg, leadingDerivative_new_pos⟩

/-- The two consecutive continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (6988042845780746035653533 : ℤ) * 1575858354604998587934835 -
      1726127110446980576306508 * 6379695698081978613367382 = -1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 4)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (6988042845780746035653533 : ℤ) = 4 * 1726127110446980576306508 + 83534403992823730427501 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 4)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (6379695698081978613367382 : ℤ) = 4 * 1575858354604998587934835 + 76262279661984261628042 := by
  norm_num

/-- The finite-horizon correction is nonnegative.  In terms of `n - 2`, its
numerator is `A * (n-2)² + (4*A+B) * (n-2) + (4*A+2*B+C)`, and all three
coefficients are nonnegative. -/
lemma correction_numerator_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ correctionA * (n : ℝ) ^ 2 + correctionB * (n : ℝ) + correctionC := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn20 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hn2
  have hA : 0 ≤ correctionA := by
    rw [correctionA_eq]
    norm_num
  have hlin : 0 ≤ 4 * correctionA + correctionB := by
    rw [correctionA_eq, correctionB_eq]
    norm_num
  have hconst : 0 ≤ 4 * correctionA + 2 * correctionB + correctionC := by
    rw [correctionA_eq, correctionB_eq, correctionC_eq]
    norm_num
  have hquad : 0 ≤ correctionA * ((n : ℝ) - 2) ^ 2 :=
    mul_nonneg hA (sq_nonneg _)
  have hlinear : 0 ≤ (4 * correctionA + correctionB) * ((n : ℝ) - 2) :=
    mul_nonneg hlin hn20
  nlinarith

/-- The rescaled eighth-moment minorant gives the exact leading-coefficient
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

/-- The optimized rescaled eighth-moment bound at every horizon. -/
theorem walkConstant_mul_sqrt_le_walk (n : ℕ) :
    walkConstant * Real.sqrt n ≤ walk n 0 := by
  by_cases h0 : n = 0
  · subst n
    simp [walk]
  by_cases h1 : n = 1
  · subst n
    norm_num [walk, walkConstant_eq]
  exact walkConstant_mul_sqrt_le_walk_of_two_le (by omega)

/-- The next convergent strictly improves the `1726127110446980576306508/1575858354604998587934835` walk constant. -/
theorem scale1726127110446980576306508_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1726127110446980576306508.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1726127110446980576306508.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `1726127110446980576306508/1575858354604998587934835` one. -/
theorem scale1726127110446980576306508_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1726127110446980576306508.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1726127110446980576306508.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1726127110446980576306508.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `1726127110446980576306508/1575858354604998587934835` file. -/
theorem scale1726127110446980576306508_walkConstant_lt_explicit_walkConstant :
    (3026697028960396422310434607009421260014253464334810509992753776888225920390251244496209726907192977731527800352014681912119541322582341054809203956161318537000752567332 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 : ℝ) < 6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 11011328356730084602905578620899828314765406490035925327324939333408306006941932302519559957552831289827322406576725549829034051264445168420547188265225551595171414247633489100800 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale1726127110446980576306508_policyConstant_lt_explicit_policyConstant :
    (756674257240099105577608651752355315003563366083702627498188444222056480097562811124052431726798244432881950088003670478029885330645585263702300989040329634250188141833 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 : ℝ) < 6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 44045313426920338411622314483599313259061625960143701309299757333633224027767729210078239830211325159309289626306902199316136205057780673682188753060902206380685656990533956403200 := by
  norm_num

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
    (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 11011328356730084602905578620899828314765406490035925327324939333408306006941932302519559957552831289827322406576725549829034051264445168420547188265225551595171414247633489100800 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 44045313426920338411622314483599313259061625960143701309299757333633224027767729210078239830211325159309289626306902199316136205057780673682188753060902206380685656990533956403200 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 44045313426920338411622314483599313259061625960143701309299757333633224027767729210078239830211325159309289626306902199316136205057780673682188753060902206380685656990533956403200 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale6988042845780746035653533
