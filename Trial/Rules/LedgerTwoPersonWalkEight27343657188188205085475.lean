import Trial.Rules.LedgerTwoPersonWalkEight751716214129557585538

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (27343657188188205085475 / 24963243068642449119948) / sqrt n`.  This is the next
continued-fraction convergent after
`751716214129557585538 / 686275228028457134099` to the maximizer of the leading
polynomial (partial quotient 36).  Its finite-horizon correction is a nonnegative
quadratic for every `n ≥ 2`, and its leading coefficient strictly improves the
`751716214129557585538 / 686275228028457134099` constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale27343657188188205085475

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 27343657188188205085475 / 24963243068642449119948

/-- The exact leading coefficient at scale
`a = (27343657188188205085475 / 24963243068642449119948) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 294569447667073666003376077905636354903277101039405894349729925351558339141797436904691069313187380987478978977252631863683430829771056888421406255650038611968

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 1178277790668294664013504311622545419613108404157623577398919701406233356567189747618764277252749523949915915909010527454733723319084227553685625022600154447872

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (27343657188188205085475 / 24963243068642449119948 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 294569447667073666003376077905636354903277101039405894349729925351558339141797436904691069313187380987478978977252631863683430829771056888421406255650038611968 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (19470788859844666212478598084608254294114266684691429321205593077593519631512128822686576606412187761749390885706415045136496346784854513549675241373143704375 / 73642361916768416500844019476409088725819275259851473587432481337889584785449359226172767328296845246869744744313157965920857707442764222105351563912509652992 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-5830057908439040510877478939998224436019248321975723637966599518902080963325399988200937085199552961268229796131475155721576412059289377144472079700779296875 / 10520337416681202357263431353772726960831325037121639083918925905412797826492765603738966761185263606695677820616165423702979672491823460300764509130358521856 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (194287618776118051452792872204653347227396474750515154767230663999677967571831867861344186697940298889492305537390455565776322432503409358896265577166748046875 / 386622400063034186629431102251147715810551195114220236334020527023920320123609135937407028473558437546066159907644079321084502964074512166053095710540675678208 : ℝ) := by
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
    0 < leadingDerivative (751716214129557585538 / 686275228028457134099 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the new continued-fraction scale, so
the two scales bracket a critical point of the leading polynomial. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (27343657188188205085475 / 24963243068642449119948 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (751716214129557585538 / 686275228028457134099 : ℝ) ∧
      leadingDerivative (27343657188188205085475 / 24963243068642449119948 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (27343657188188205085475 : ℤ) * 686275228028457134099 -
      751716214129557585538 * 24963243068642449119948 = 1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 36)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (27343657188188205085475 : ℤ) = 36 * 751716214129557585538 + 281873479524132006107 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 36)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (24963243068642449119948 : ℤ) = 36 * 686275228028457134099 + 257334859617992292384 := by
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

/-- The next convergent strictly improves the `751716214129557585538/686275228028457134099` walk constant. -/
theorem scale751716214129557585538_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale751716214129557585538.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale751716214129557585538.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `751716214129557585538/686275228028457134099` one. -/
theorem scale751716214129557585538_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale751716214129557585538.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale751716214129557585538.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale751716214129557585538.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `751716214129557585538/686275228028457134099` file. -/
theorem scale751716214129557585538_walkConstant_lt_explicit_walkConstant :
    (1123949952119184767255853727956353684619263689159530144011140737994697735570620921323916492338533928079807455137465677242225132152951099772014381163 / 1792372483609752955553388064116142749404955799047515935415575956012300150344221440526373198407368332389221021555444552081294264424217233034898217475 : ℝ) <
      184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 294569447667073666003376077905636354903277101039405894349729925351558339141797436904691069313187380987478978977252631863683430829771056888421406255650038611968 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale751716214129557585538_policyConstant_lt_explicit_policyConstant :
    (1123949952119184767255853727956353684619263689159530144011140737994697735570620921323916492338533928079807455137465677242225132152951099772014381163 / 7169489934439011822213552256464570997619823196190063741662303824049200601376885762105492793629473329556884086221778208325177057696868932139592869900 : ℝ) <
      184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 1178277790668294664013504311622545419613108404157623577398919701406233356567189747618764277252749523949915915909010527454733723319084227553685625022600154447872 := by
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
    (184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 294569447667073666003376077905636354903277101039405894349729925351558339141797436904691069313187380987478978977252631863683430829771056888421406255650038611968 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 1178277790668294664013504311622545419613108404157623577398919701406233356567189747618764277252749523949915915909010527454733723319084227553685625022600154447872 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 1178277790668294664013504311622545419613108404157623577398919701406233356567189747618764277252749523949915915909010527454733723319084227553685625022600154447872 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale27343657188188205085475
