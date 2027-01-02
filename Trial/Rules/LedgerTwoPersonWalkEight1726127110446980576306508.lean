import Trial.Rules.LedgerTwoPersonWalkEight83534403992823730427501

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (1726127110446980576306508 / 1575858354604998587934835) / sqrt n`.  This is the next
continued-fraction convergent after
`83534403992823730427501 / 76262279661984261628042` to the maximizer of the leading
polynomial (partial quotient 20).  Its finite-horizon correction is a nonnegative
quadratic for every `n ≥ 2`, and its leading coefficient strictly improves the
`83534403992823730427501 / 76262279661984261628042` constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale1726127110446980576306508

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 1726127110446980576306508 / 1575858354604998587934835

/-- The exact leading coefficient at scale
`a = (1726127110446980576306508 / 1575858354604998587934835) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  3026697028960396422310434607009421260014253464334810509992753776888225920390251244496209726907192977731527800352014681912119541322582341054809203956161318537000752567332 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  756674257240099105577608651752355315003563366083702627498188444222056480097562811124052431726798244432881950088003670478029885330645585263702300989040329634250188141833 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (1726127110446980576306508 / 1575858354604998587934835 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (3026697028960396422310434607009421260014253464334810509992753776888225920390251244496209726907192977731527800352014681912119541322582341054809203956161318537000752567332 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  norm_num

lemma correctionA_eq : correctionA =
    (1276162808015779207532692460893306158465430633464563853000062077217378485229170450577030728815076222309596082261359345575048784806794329778307934903482597037577422780792 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-13374065600060298367081065406183479564149128898161296748407757025168408998547171431359783021900317037423718267654607670262503026999634636761098905933280440215758253301504 / 24133496605891296251799264145992430159381019881707661860606508584088818004189173054436441817494233043257196468067118299383351980755114010743081896579371221931263908046875 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (12127697690396851078984442713739044158299435904811744032550774576149726071366705508084776203355626536558820877904252323965655959979660284402100728687162434116965344013056 / 24133496605891296251799264145992430159381019881707661860606508584088818004189173054436441817494233043257196468067118299383351980755114010743081896579371221931263908046875 : ℝ) := by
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
    0 < leadingDerivative (83534403992823730427501 / 76262279661984261628042 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the new continued-fraction scale, so
the two scales bracket a critical point of the leading polynomial. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (1726127110446980576306508 / 1575858354604998587934835 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (83534403992823730427501 / 76262279661984261628042 : ℝ) ∧
      leadingDerivative (1726127110446980576306508 / 1575858354604998587934835 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (1726127110446980576306508 : ℤ) * 76262279661984261628042 -
      83534403992823730427501 * 1575858354604998587934835 = 1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 20)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (1726127110446980576306508 : ℤ) = 20 * 83534403992823730427501 + 55439030590505967756488 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 20)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (1575858354604998587934835 : ℤ) = 20 * 76262279661984261628042 + 50612761365313355373995 := by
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

/-- The next convergent strictly improves the `83534403992823730427501/76262279661984261628042` walk constant. -/
theorem scale83534403992823730427501_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale83534403992823730427501.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale83534403992823730427501.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `83534403992823730427501/76262279661984261628042` one. -/
theorem scale83534403992823730427501_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale83534403992823730427501.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale83534403992823730427501.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale83534403992823730427501.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `83534403992823730427501/76262279661984261628042` file. -/
theorem scale83534403992823730427501_walkConstant_lt_explicit_walkConstant :
    (240839187317155987687224312315153465265762098047514348477146105547112158792210001864255956669827169335428013443620529695432027321574688490402215031615661953257415051 / 384068286589001342901000393150339935153634104042319899013290560348654681424545105119251345071256622155168959656643801468782750850318290023863501201347000882105548800 : ℝ) <
      3026697028960396422310434607009421260014253464334810509992753776888225920390251244496209726907192977731527800352014681912119541322582341054809203956161318537000752567332 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale83534403992823730427501_policyConstant_lt_explicit_policyConstant :
    (240839187317155987687224312315153465265762098047514348477146105547112158792210001864255956669827169335428013443620529695432027321574688490402215031615661953257415051 / 1536273146356005371604001572601359740614536416169279596053162241394618725698180420477005380285026488620675838626575205875131003401273160095454004805388003528422195200 : ℝ) <
      756674257240099105577608651752355315003563366083702627498188444222056480097562811124052431726798244432881950088003670478029885330645585263702300989040329634250188141833 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 := by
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
    (3026697028960396422310434607009421260014253464334810509992753776888225920390251244496209726907192977731527800352014681912119541322582341054809203956161318537000752567332 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (756674257240099105577608651752355315003563366083702627498188444222056480097562811124052431726798244432881950088003670478029885330645585263702300989040329634250188141833 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      756674257240099105577608651752355315003563366083702627498188444222056480097562811124052431726798244432881950088003670478029885330645585263702300989040329634250188141833 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale1726127110446980576306508
