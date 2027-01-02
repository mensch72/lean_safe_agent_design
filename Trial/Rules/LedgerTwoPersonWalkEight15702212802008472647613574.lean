import Trial.Rules.LedgerTwoPersonWalkEight1726127110446980576306508

/-!
# A second consecutive continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (15702212802008472647613574 / 14335249750768955814669599) / sqrt n`.  This is the continued-fraction
convergent two steps after
`1726127110446980576306508 / 1575858354604998587934835` (partial quotients `4, 2`), and hence the next convergent after
`6988042845780746035653533 / 6379695698081978613367382` to the maximizer of the leading
polynomial.  Its finite-horizon correction is a nonnegative quadratic for every
`n ≥ 2`, and its leading coefficient strictly improves the
`6988042845780746035653533 / 6379695698081978613367382` constant (and the earlier `1726127110446980576306508 / 1575858354604998587934835` constant).

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale15702212802008472647613574

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The second next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 15702212802008472647613574 / 14335249750768955814669599

/-- The exact leading coefficient at scale
`a = (15702212802008472647613574 / 14335249750768955814669599) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 3110117912101539239983816909327255560173713260475019184695949232161696528297402565402823054865764909623737911512983308613139780197550587087612269190672093667183225047700383179975

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 12440471648406156959935267637309022240694853041900076738783796928646786113189610261611292219463059638494951646051933234452559120790202348350449076762688374668732900190801532719900

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (15702212802008472647613574 / 14335249750768955814669599 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 3110117912101539239983816909327255560173713260475019184695949232161696528297402565402823054865764909623737911512983308613139780197550587087612269190672093667183225047700383179975 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  norm_num

lemma correctionA_eq : correctionA =
    (3289218195591918290244023456138738938606041275404886549464227841548115500971923438097091284158176096308046420396357103143517962386505064831715013050207321626025435524621186944163 / 12440471648406156959935267637309022240694853041900076738783796928646786113189610261611292219463059638494951646051933234452559120790202348350449076762688374668732900190801532719900 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-689413915598367136667460267050914467429334697191061647465345846974070947530317928337839768298585221229000818270145390267344828931253175239029554936526502168342496442346604016849 / 1244047164840615695993526763730902224069485304190007673878379692864678611318961026161129221946305963849495164605193323445255912079020234835044907676268837466873290019080153271990 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (62516543599816575540498036722806452954363841741804017919984925001880360476671303724346917226013375923692724238903603124035612306164138819350747480975613086138846465276533356022 / 124404716484061569599352676373090222406948530419000767387837969286467861131896102616112922194630596384949516460519332344525591207902023483504490767626883746687329001908015327199 : ℝ) := by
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

/-- The leading polynomial is increasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (6988042845780746035653533 / 6379695698081978613367382 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the new continued-fraction scale, so
the two scales bracket a critical point of the leading polynomial. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (15702212802008472647613574 / 14335249750768955814669599 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (6988042845780746035653533 / 6379695698081978613367382 : ℝ) ∧
      leadingDerivative (15702212802008472647613574 / 14335249750768955814669599 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (15702212802008472647613574 : ℤ) * 6379695698081978613367382 -
      6988042845780746035653533 * 14335249750768955814669599 = 1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 2)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (15702212802008472647613574 : ℤ) = 2 * 6988042845780746035653533 + 1726127110446980576306508 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 2)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (14335249750768955814669599 : ℤ) = 2 * 6379695698081978613367382 + 1575858354604998587934835 := by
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

/-- The second next convergent strictly improves the explicit `6988042845780746035653533/6379695698081978613367382` walk constant. -/
theorem scale6988042845780746035653533_walkConstant_lt_explicit_walkConstant :
    (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 11011328356730084602905578620899828314765406490035925327324939333408306006941932302519559957552831289827322406576725549829034051264445168420547188265225551595171414247633489100800 : ℝ) <
      1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 3110117912101539239983816909327255560173713260475019184695949232161696528297402565402823054865764909623737911512983308613139780197550587087612269190672093667183225047700383179975 := by
  norm_num

/-- The induced policy constant strictly improves the explicit `6988042845780746035653533/6379695698081978613367382` one. -/
theorem scale6988042845780746035653533_policyConstant_lt_explicit_policyConstant :
    (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 44045313426920338411622314483599313259061625960143701309299757333633224027767729210078239830211325159309289626306902199316136205057780673682188753060902206380685656990533956403200 : ℝ) <
      1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 12440471648406156959935267637309022240694853041900076738783796928646786113189610261611292219463059638494951646051933234452559120790202348350449076762688374668732900190801532719900 := by
  norm_num

/-- The second next convergent also strictly improves the explicit `1726127110446980576306508/1575858354604998587934835` walk constant. -/
theorem scale1726127110446980576306508_walkConstant_lt_explicit_walkConstant :
    (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 11011328356730084602905578620899828314765406490035925327324939333408306006941932302519559957552831289827322406576725549829034051264445168420547188265225551595171414247633489100800 : ℝ) <
      1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 3110117912101539239983816909327255560173713260475019184695949232161696528297402565402823054865764909623737911512983308613139780197550587087612269190672093667183225047700383179975 := by
  norm_num

/-- The induced policy constant also strictly improves the explicit `1726127110446980576306508/1575858354604998587934835` one. -/
theorem scale1726127110446980576306508_policyConstant_lt_explicit_policyConstant :
    (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 44045313426920338411622314483599313259061625960143701309299757333633224027767729210078239830211325159309289626306902199316136205057780673682188753060902206380685656990533956403200 : ℝ) <
      1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 12440471648406156959935267637309022240694853041900076738783796928646786113189610261611292219463059638494951646051933234452559120790202348350449076762688374668732900190801532719900 := by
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
    (1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 3110117912101539239983816909327255560173713260475019184695949232161696528297402565402823054865764909623737911512983308613139780197550587087612269190672093667183225047700383179975 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 12440471648406156959935267637309022240694853041900076738783796928646786113189610261611292219463059638494951646051933234452559120790202348350449076762688374668732900190801532719900 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 12440471648406156959935267637309022240694853041900076738783796928646786113189610261611292219463059638494951646051933234452559120790202348350449076762688374668732900190801532719900 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale15702212802008472647613574
