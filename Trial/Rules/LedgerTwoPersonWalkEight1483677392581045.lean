import Trial.Rules.LedgerTwoPersonWalkEight1071382570577377

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (1483677392581045 / 1354515203710553) / sqrt n`.  This is the next
continued-fraction convergent after `1071382570577377 / 978112889024344` to the
maximizer of the leading polynomial (partial quotient 2).  Its finite-horizon
correction is a nonnegative quadratic for every `n ≥ 2`, and its leading
coefficient strictly improves the `1071382570577377 / 978112889024344` constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale1483677392581045

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 1483677392581045 / 1354515203710553

/-- The exact leading coefficient at scale `a = (1483677392581045/1354515203710553) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611 /
    42830895024941451750579696243536773154678874593645837925287433904859626283619224173095113478129800900973245440

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611 /
    171323580099765807002318784974147092618715498374583351701149735619438505134476896692380453912519203603892981760

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (1483677392581045 / 1354515203710553 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611 /
      42830895024941451750579696243536773154678874593645837925287433904859626283619224173095113478129800900973245440 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (566217114716764039286416055314194095091243907254586429367142846401785403451531764407453935203224859637935035 / 2141544751247072587528984812176838657733943729682291896264371695242981314180961208654755673906490045048662272 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-1186780368231078769996259257691577047441541628583430666229704141860917509481706683717918803222307362772164375 / 2141544751247072587528984812176838657733943729682291896264371695242981314180961208654755673906490045048662272 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (269045217086782618026348651258665931826428950358156979734582261366354607295918403524815739826940444552578125 / 535386187811768146882246203044209664433485932420572974066092923810745328545240302163688918476622511262165568 : ℝ) := by
  rw [correctionC, scale_eq]
  norm_num

/-- The registered walk constant is exactly the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The two consecutive continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (1483677392581045 : ℤ) * 978112889024344 - 1071382570577377 * 1354515203710553 = -1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (1483677392581045 : ℤ) = 1 * 1071382570577377 + 412294822003668 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (1354515203710553 : ℤ) = 1 * 978112889024344 + 376402314686209 := by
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

/-- The next convergent strictly improves the `1071382570577377/978112889024344` walk constant. -/
theorem scale1071382570577377_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1071382570577377.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1071382570577377.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `1071382570577377/978112889024344` one. -/
theorem scale1071382570577377_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1071382570577377.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1071382570577377.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1071382570577377.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `1071382570577377/978112889024344` file. -/
theorem scale1071382570577377_walkConstant_lt_explicit_walkConstant :
    (13749330240743737745417890602637603506498892537355079456346228601856286318485376251897451559648597702052682143 /
    21926173087250836863252966621963097261481411827872054513085845134134658226840902143648431249522293188486758400 : ℝ) <
      26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611 /
        42830895024941451750579696243536773154678874593645837925287433904859626283619224173095113478129800900973245440 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale1071382570577377_policyConstant_lt_explicit_policyConstant :
    (13749330240743737745417890602637603506498892537355079456346228601856286318485376251897451559648597702052682143 /
      87704692349003347453011866487852389045925647311488218052343380536538632907363608574593724998089172753947033600 : ℝ) <
      26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611 /
        171323580099765807002318784974147092618715498374583351701149735619438505134476896692380453912519203603892981760 := by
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
    (26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611 /
      42830895024941451750579696243536773154678874593645837925287433904859626283619224173095113478129800900973245440 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611 /
          171323580099765807002318784974147092618715498374583351701149735619438505134476896692380453912519203603892981760 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      26858135154782972899222222837712521063278291551781631191073900958080106574695616414102436934926953253347289611 /
        171323580099765807002318784974147092618715498374583351701149735619438505134476896692380453912519203603892981760 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale1483677392581045
