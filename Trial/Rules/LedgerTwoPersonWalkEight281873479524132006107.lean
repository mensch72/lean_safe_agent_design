import Trial.Rules.LedgerTwoPersonWalkEight187969255081293573324

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (281873479524132006107 / 257334859617992292384) / sqrt n`.  This is the next
continued-fraction convergent after `187969255081293573324 / 171605508792472549331` to
the maximizer of the leading polynomial (partial quotient 1).  Its
finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`, and its
leading coefficient strictly improves the `187969255081293573324 / 171605508792472549331`
constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale281873479524132006107

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 281873479524132006107 / 257334859617992292384

/-- The exact leading coefficient at scale
`a = (281873479524132006107 / 257334859617992292384) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151 / 637689198770354379125291758270120522512937858982910117294494092188251016133255287166439401529276959789090447489381117309893312101478646581873868800

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151 / 2550756795081417516501167033080482090051751435931640469177976368753004064533021148665757606117107839156361789957524469239573248405914586327495475200

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (281873479524132006107 / 257334859617992292384 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151 / 637689198770354379125291758270120522512937858982910117294494092188251016133255287166439401529276959789090447489381117309893312101478646581873868800 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (42150711303550288264991808057564714956631982149178888860881321209527191392724317540659494815370867812519060078271903843689854805243180639307098513 / 159422299692588594781322939567530130628234464745727529323623523047062754033313821791609850382319239947272611872345279327473328025369661645468467200 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-17669418808384970628569860759371939021929001185355530334591135772816367667985189868352050095845418037412812371903923236443147582633644000857740687 / 31884459938517718956264587913506026125646892949145505864724704609412550806662764358321970076463847989454522374469055865494665605073932329093693440 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (2403413173838540274282072814875477562888164621865866838747060709201371734341160968177031552753382820188179327509852721627913131807501153386199331 / 4782668990777657843439688187025903918847033942371825879708705691411882620999414653748295511469577198418178356170358379824199840761089849364054016 : ℝ) := by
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
    0 < leadingDerivative (187969255081293573324 / 171605508792472549331 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the new continued-fraction scale, so
the two scales bracket a critical point of the leading polynomial. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (281873479524132006107 / 257334859617992292384 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (281873479524132006107 : ℤ) * 171605508792472549331 -
      187969255081293573324 * 257334859617992292384 = 1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (281873479524132006107 : ℤ) = 1 * 187969255081293573324 + 93904224442838432783 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (257334859617992292384 : ℤ) = 1 * 171605508792472549331 + 85729350825519743053 := by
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

/-- The next convergent strictly improves the `187969255081293573324/171605508792472549331` walk constant. -/
theorem scale187969255081293573324_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale187969255081293573324.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale187969255081293573324.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `187969255081293573324/171605508792472549331` one. -/
theorem scale187969255081293573324_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale187969255081293573324.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale187969255081293573324.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale187969255081293573324.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `187969255081293573324/171605508792472549331` file. -/
theorem scale187969255081293573324_walkConstant_lt_explicit_walkConstant :
    (68703251368089428303951435929312527622075470437972048374288280522445468273355467700570665569390965069410708334611131162468572031373893054963988 / 109561655351740720355278342545750666984031198622162339003083384756641813646985312937170620315906307794150844084515492854476324005205583230430275 : ℝ) <
      399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151 / 637689198770354379125291758270120522512937858982910117294494092188251016133255287166439401529276959789090447489381117309893312101478646581873868800 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale187969255081293573324_policyConstant_lt_explicit_policyConstant :
    (17175812842022357075987858982328131905518867609493012093572070130611367068338866925142666392347741267352677083652782790617143007843473263740997 / 109561655351740720355278342545750666984031198622162339003083384756641813646985312937170620315906307794150844084515492854476324005205583230430275 : ℝ) <
      399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151 / 2550756795081417516501167033080482090051751435931640469177976368753004064533021148665757606117107839156361789957524469239573248405914586327495475200 := by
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
    (399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151 / 637689198770354379125291758270120522512937858982910117294494092188251016133255287166439401529276959789090447489381117309893312101478646581873868800 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151 / 2550756795081417516501167033080482090051751435931640469177976368753004064533021148665757606117107839156361789957524469239573248405914586327495475200 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      399878234562828962372394371659751978149717240185359847249444078073330968988721535270252931108296803230141267853818717038169519858134959810364055151 / 2550756795081417516501167033080482090051751435931640469177976368753004064533021148665757606117107839156361789957524469239573248405914586327495475200 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale281873479524132006107
