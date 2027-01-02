import Trial.Rules.LedgerTwoPersonWalkEight15702212802008472647613574

/-!
# A third consecutive continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (69796894053814636626107829 / 63720694701157801872045778) / sqrt n`.  This is the next
continued-fraction convergent after
`15702212802008472647613574 / 14335249750768955814669599` (partial quotient `4`), and hence the next convergent after
`6988042845780746035653533 / 6379695698081978613367382` to the maximizer of the leading
polynomial.  Its finite-horizon correction is a nonnegative quadratic for every
`n ≥ 2`, and its leading coefficient strictly improves the
`15702212802008472647613574 / 14335249750768955814669599` constant (as well as the earlier
`6988042845780746035653533 / 6379695698081978613367382` and `1726127110446980576306508 / 1575858354604998587934835` constants).

The derivative of the leading polynomial is also shown to be strictly
decreasing as a function of `s ^ 2`, so the two consecutive continued-fraction
scales bracket the unique maximizer, with the derivative positive below the
new scale and negative above the previous one.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale69796894053814636626107829

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 69796894053814636626107829 / 63720694701157801872045778

/-- The exact leading coefficient at scale
`a = (69796894053814636626107829 / 63720694701157801872045778) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 109195182633419793210739392568175361281751100759586333636803352415870163428973361390915183155874681088607204443953478049012423041447744852022397520865885998494767563149818906644083507200

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 436780730533679172842957570272701445127004403038345334547213409663480653715893445563660732623498724354428817775813912196049692165790979408089590083463543993979070252599275626576334028800

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (69796894053814636626107829 / 63720694701157801872045778 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 109195182633419793210739392568175361281751100759586333636803352415870163428973361390915183155874681088607204443953478049012423041447744852022397520865885998494767563149818906644083507200 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  norm_num

lemma correctionA_eq : correctionA =
    (7217708293938409506105906284350623728443159154848616346234975799024667939488103859764367941642542329849419709196355765918667082604448286174034138411562243813297696093747248817707169237 / 27298795658354948302684848142043840320437775189896583409200838103967540857243340347728795788968670272151801110988369512253105760361936213005599380216471499623691890787454726661020876800 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-3025636026968058566045216943944809248328665629154363876906495971399257060436757421223382963769179741156800814767881852308981403719594578408958319253922225850392822687694584221350797603 / 5459759131670989660536969628408768064087555037979316681840167620793508171448668069545759157793734054430360222197673902450621152072387242601119876043294299924738378157490945332204175360 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (137183412110961194112543347270220560978675557693643601965579091370047120591435237938106469688402555656056782398149302739157443731775736911469003166526407448916654369489531880810469453 / 272987956583549483026848481420438403204377751898965834092008381039675408572433403477287957889686702721518011109883695122531057603619362130055993802164714996236918907874547266610208768 : ℝ) := by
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
    leadingDerivative (15702212802008472647613574 / 14335249750768955814669599 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the new continued-fraction scale. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (69796894053814636626107829 / 63720694701157801872045778 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from negative to positive across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (15702212802008472647613574 / 14335249750768955814669599 : ℝ) < 0 ∧
      0 < leadingDerivative (69796894053814636626107829 / 63720694701157801872045778 : ℝ) :=
  ⟨leadingDerivative_prev_neg, leadingDerivative_new_pos⟩

/-- The new numerator is the next continued-fraction step (partial quotient 4)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (69796894053814636626107829 : ℤ) = 4 * 15702212802008472647613574 + 6988042845780746035653533 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 4)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (63720694701157801872045778 : ℤ) = 4 * 14335249750768955814669599 + 6379695698081978613367382 := by
  norm_num

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (15702212802008472647613574 : ℤ) * 63720694701157801872045778 - 69796894053814636626107829 * 14335249750768955814669599 = 1 := by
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
new scale squared. -/
lemma leadingDerivative_pos_of_sq_le_new {s : ℝ}
    (hs : s ^ 2 ≤ (69796894053814636626107829 / 63720694701157801872045778 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (69796894053814636626107829 / 63720694701157801872045778 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((69796894053814636626107829 / 63720694701157801872045778 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (69796894053814636626107829 / 63720694701157801872045778 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (15702212802008472647613574 / 14335249750768955814669599 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (15702212802008472647613574 / 14335249750768955814669599 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((15702212802008472647613574 / 14335249750768955814669599 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (15702212802008472647613574 / 14335249750768955814669599 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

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

/-- The new convergent strictly improves the explicit
`15702212802008472647613574/14335249750768955814669599` walk constant. -/
theorem scale15702212802008472647613574_walkConstant_lt_explicit_walkConstant :
    (1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 3110117912101539239983816909327255560173713260475019184695949232161696528297402565402823054865764909623737911512983308613139780197550587087612269190672093667183225047700383179975 : ℝ) <
      68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 109195182633419793210739392568175361281751100759586333636803352415870163428973361390915183155874681088607204443953478049012423041447744852022397520865885998494767563149818906644083507200 := by
  norm_num

/-- The induced policy constant strictly improves the explicit
`15702212802008472647613574/14335249750768955814669599` one. -/
theorem scale15702212802008472647613574_policyConstant_lt_explicit_policyConstant :
    (1950273679359068126951845600553448614068579271467100176309217576728699418635251945121219299697960995932792616709962120658740375806449750560042095310938197052474197327885350841743 / 12440471648406156959935267637309022240694853041900076738783796928646786113189610261611292219463059638494951646051933234452559120790202348350449076762688374668732900190801532719900 : ℝ) <
      68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 436780730533679172842957570272701445127004403038345334547213409663480653715893445563660732623498724354428817775813912196049692165790979408089590083463543993979070252599275626576334028800 := by
  norm_num

/-- The new convergent strictly improves the explicit
`6988042845780746035653533/6379695698081978613367382` walk constant. -/
theorem scale6988042845780746035653533_walkConstant_lt_explicit_walkConstant :
    (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 11011328356730084602905578620899828314765406490035925327324939333408306006941932302519559957552831289827322406576725549829034051264445168420547188265225551595171414247633489100800 : ℝ) <
      68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 109195182633419793210739392568175361281751100759586333636803352415870163428973361390915183155874681088607204443953478049012423041447744852022397520865885998494767563149818906644083507200 := by
  norm_num

/-- The induced policy constant strictly improves the explicit
`6988042845780746035653533/6379695698081978613367382` one. -/
theorem scale6988042845780746035653533_policyConstant_lt_explicit_policyConstant :
    (6904916300874223447593229136555560576826010779684548230183832306093557575999165630640704083467568101543278375379018524719062872159473451746148072338324989278906088841389973078971 / 44045313426920338411622314483599313259061625960143701309299757333633224027767729210078239830211325159309289626306902199316136205057780673682188753060902206380685656990533956403200 : ℝ) <
      68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 436780730533679172842957570272701445127004403038345334547213409663480653715893445563660732623498724354428817775813912196049692165790979408089590083463543993979070252599275626576334028800 := by
  norm_num

/-- The new convergent strictly improves the explicit
`1726127110446980576306508 / 1575858354604998587934835` walk constant. -/
theorem scale1726127110446980576306508_walkConstant_lt_explicit_walkConstant :
    (3026697028960396422310434607009421260014253464334810509992753776888225920390251244496209726907192977731527800352014681912119541322582341054809203956161318537000752567332 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 : ℝ) <
      68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 109195182633419793210739392568175361281751100759586333636803352415870163428973361390915183155874681088607204443953478049012423041447744852022397520865885998494767563149818906644083507200 := by
  norm_num

/-- The induced policy constant strictly improves the explicit
`1726127110446980576306508 / 1575858354604998587934835` one. -/
theorem scale1726127110446980576306508_policyConstant_lt_explicit_policyConstant :
    (756674257240099105577608651752355315003563366083702627498188444222056480097562811124052431726798244432881950088003670478029885330645585263702300989040329634250188141833 / 4826699321178259250359852829198486031876203976341532372121301716817763600837834610887288363498846608651439293613423659876670396151022802148616379315874244386252781609375 : ℝ) <
      68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 436780730533679172842957570272701445127004403038345334547213409663480653715893445563660732623498724354428817775813912196049692165790979408089590083463543993979070252599275626576334028800 := by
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
    (68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 109195182633419793210739392568175361281751100759586333636803352415870163428973361390915183155874681088607204443953478049012423041447744852022397520865885998494767563149818906644083507200 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 436780730533679172842957570272701445127004403038345334547213409663480653715893445563660732623498724354428817775813912196049692165790979408089590083463543993979070252599275626576334028800 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      68473445901883959343893962933658336550205009074080953703882479325591565345225817701017170283286375871369349416917782557146270008288008331114231028475921037780214687962619391258035443219 / 436780730533679172842957570272701445127004403038345334547213409663480653715893445563660732623498724354428817775813912196049692165790979408089590083463543993979070252599275626576334028800 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale69796894053814636626107829
