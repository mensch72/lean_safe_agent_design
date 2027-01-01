import Trial.Rules.LedgerTwoPersonWalkEight160806195616707758

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (93904224442838432783 / 85729350825519743053) / sqrt n`.  This is the next
continued-fraction convergent after `160806195616707758 / 146807141433063225` to
the maximizer of the leading polynomial (partial quotient 583).  Its
finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`, and its
leading coefficient strictly improves the `160806195616707758 / 146807141433063225`
constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale93904224442838432783

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 93904224442838432783 / 85729350825519743053

/-- The exact leading coefficient at scale
`a = (93904224442838432783 / 85729350825519743053) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381 / 871257863866643876288701712756744185801113742200998745057830083904389475864910109278044029258123124611762161208436154137831754763235764962227200

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381 / 3485031455466575505154806851026976743204454968803994980231320335617557903459640437112176117032492498447048644833744616551327019052943059848908800

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (93904224442838432783 / 85729350825519743053 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381 / 871257863866643876288701712756744185801113742200998745057830083904389475864910109278044029258123124611762161208436154137831754763235764962227200 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (57589400544348843429344031070721699490835051724036494266014486416260816836738299175659705129168096835342344419940230891030011939743226712129521 / 217814465966660969072175428189186046450278435550249686264457520976097368966227527319511007314530781152940540302109038534457938690808941240556800 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-24141258965094254329324110015078785603301104587804867211928275006075738450701350605965015118753035151224774276198200924913382082690988396590561 / 43562893193332193814435085637837209290055687110049937252891504195219473793245505463902201462906156230588108060421807706891587738161788248111360 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (1094573255992275990969485858259819746820140258752948547555159591090140689960224792381302131042039651420648067439735235013915517842203273803359 / 2178144659666609690721754281891860464502784355502496862644575209760973689662275273195110073145307811529405403021090385344579386908089412405568 : ℝ) := by
  rw [correctionC, scale_eq]
  norm_num

/-- The registered walk constant is exactly the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (93904224442838432783 : ℤ) * 146807141433063225 - 160806195616707758 * 85729350825519743053 = 1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 583)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (93904224442838432783 : ℤ) = 583 * 160806195616707758 + 154212398297809869 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 583)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (85729350825519743053 : ℤ) = 583 * 146807141433063225 + 140787370043882878 := by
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

/-- The next convergent strictly improves the `160806195616707758/146807141433063225` walk constant. -/
theorem scale160806195616707758_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale160806195616707758.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale160806195616707758.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `160806195616707758/146807141433063225` one. -/
theorem scale160806195616707758_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale160806195616707758.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale160806195616707758.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale160806195616707758.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `160806195616707758/146807141433063225` file. -/
theorem scale160806195616707758_walkConstant_lt_explicit_walkConstant :
    (61440921757129940239744860516306576014754695614490376618891054701558105252634378355423900880338298424910220678293037914 / 97980356970042142528929632201432396427741468772513999549798649232549623901384948101986847400148812094261590091552734375 : ℝ) <
      546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381 / 871257863866643876288701712756744185801113742200998745057830083904389475864910109278044029258123124611762161208436154137831754763235764962227200 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale160806195616707758_policyConstant_lt_explicit_policyConstant :
    (30720460878564970119872430258153288007377347807245188309445527350779052626317189177711950440169149212455110339146518957 / 195960713940084285057859264402864792855482937545027999099597298465099247802769896203973694800297624188523180183105468750 : ℝ) <
      546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381 / 3485031455466575505154806851026976743204454968803994980231320335617557903459640437112176117032492498447048644833744616551327019052943059848908800 := by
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
    (546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381 / 871257863866643876288701712756744185801113742200998745057830083904389475864910109278044029258123124611762161208436154137831754763235764962227200 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381 / 3485031455466575505154806851026976743204454968803994980231320335617557903459640437112176117032492498447048644833744616551327019052943059848908800 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      546343041600490415762889053206389507843355877082731923351858887461282037212627285271934786038264825437761343784021641034191386353116773448226381 / 3485031455466575505154806851026976743204454968803994980231320335617557903459640437112176117032492498447048644833744616551327019052943059848908800 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale93904224442838432783
