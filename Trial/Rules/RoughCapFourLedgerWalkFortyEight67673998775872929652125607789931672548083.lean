import Trial.Rules.RoughCapFourLedgerWalkFortySeven11186308408509909343186853923038913100144

/-!
# Scale Forty-Eight for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456) / sqrt n`.

This is the next continued-fraction convergent after the Forty-Seven scale,
with exact partial quotient `6` from the Forty-Seven and Forty-Six convergents:
`p = 6 * p(Forty-Seven) + p(Forty-Six)` and
`q = 6 * q(Forty-Seven) + q(Forty-Six)`, with determinant `-1` against
Forty-Seven and determinant `6` against Forty-Six.  The derivative of the
leading polynomial is positive at the new scale (the `k = 6` intermediate
fraction) and negative at the previous Forty-Seven scale.  It is also negative
at the `k = 7` intermediate fraction
`78860307184382838995312461712970585648227 / 71995088409825093093519304165323820054717`,
so the unique positive critical point lies strictly between the `k = 6` and
`k = 7` intermediate fractions.  This certifies that the next partial quotient
is exactly `6` without assuming decimal expansions.  Every determinant,
derivative-sign, ordering, and strict-improvement certificate in this file is
an exact rational calculation verified by Lean.

The finite-horizon correction numerator is a nonnegative quadratic in the
horizon `n` for every `n ≥ 2`, and the leading coefficient strictly improves
the Forty-Seven walk constant.  This gives an explicit rational no-lot
two-person lower bound for every horizon; it is not a claim about the global
ledger constant or any optimality property.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456

/-- The `k = 7` intermediate fraction between the Forty-Seven and Forty-Six
convergents, used to pin the next partial quotient at exactly `6`. -/
noncomputable def k7Scale : ℝ := 78860307184382838995312461712970585648227 / 71995088409825093093519304165323820054717

/-- The leading coefficient at scale
`a = (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (55159761423967321131141512228782347120687831740302284001209420480121387011218058240205252016771336548941468080485989494017553408722710780228293613012500934333986602763899502447969285500354504236898170982270615125972397824074936167699849478718456126740836298981730787283376359686802115182757 / 87963737524421205775151070055630667782727166910687609880988203023090133416732250100501379475421628279887936705014386034304793795898662336981646558004815690594892063900182194420685457263824263485508695206940602840934611719677603870014483663106712577585827697035201072883423751881969211801600 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (55159761423967321131141512228782347120687831740302284001209420480121387011218058240205252016771336548941468080485989494017553408722710780228293613012500934333986602763899502447969285500354504236898170982270615125972397824074936167699849478718456126740836298981730787283376359686802115182757 / 351854950097684823100604280222522671130908667642750439523952812092360533666929000402005517901686513119551746820057544137219175183594649347926586232019262762379568255600728777682741829055297053942034780827762411363738446878710415480057934652426850310343310788140804291533695007527876847206400 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (5814327908835078939290037048985271429085021160471595528625950600120030304750786478640337717550328898406239378212319432419824277441031177720908584029599864620915175803773797783553855732850634785005699329368678975721460860491764824576828889026809775209521243647634633976949571453759627451611 / 21990934381105301443787767513907666945681791727671902470247050755772533354183062525125344868855407069971984176253596508576198448974665584245411639501203922648723015975045548605171364315956065871377173801735150710233652929919400967503620915776678144396456924258800268220855937970492302950400 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-2437344275654843430132796975338344232678801740408852376559225297196875512003708786114179152049472324680459759443736711557015138850432755524049318605461184483452247469708393312096645153200841576252114512126271665529120479416883805257351379041686093892033300120158665183481606887340535829509 / 4398186876221060288757553502781533389136358345534380494049410151154506670836612505025068973771081413994396835250719301715239689794933116849082327900240784529744603195009109721034272863191213174275434760347030142046730585983880193500724183155335628879291384851760053644171187594098460590080 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (110510055156406437445409203951280336749298195332027659702634696524917294046468647568612639396840606142583120780816645985370105573472792465041093240678742262508548130185818010821525274140794383899845854319593656767465434389233504783347766767314641358953401354932803332292585165009702051659 / 219909343811053014437877675139076669456817917276719024702470507557725333541830625251253448688554070699719841762535965085761984489746655842454116395012039226487230159750455486051713643159560658713771738017351507102336529299194009675036209157766781443964569242588002682208559379704923029504 : ℝ)

lemma scale_eq : scale = (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) := rfl

lemma k7Scale_eq : k7Scale = (78860307184382838995312461712970585648227 / 71995088409825093093519304165323820054717 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (55159761423967321131141512228782347120687831740302284001209420480121387011218058240205252016771336548941468080485989494017553408722710780228293613012500934333986602763899502447969285500354504236898170982270615125972397824074936167699849478718456126740836298981730787283376359686802115182757 / 87963737524421205775151070055630667782727166910687609880988203023090133416732250100501379475421628279887936705014386034304793795898662336981646558004815690594892063900182194420685457263824263485508695206940602840934611719677603870014483663106712577585827697035201072883423751881969211801600 : ℝ) := rfl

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

/-- The leading polynomial is increasing at the new (lower) continued-fraction
scale. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous Forty-Seven
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the `k = 7` intermediate fraction,
so the critical point lies strictly below that fraction. -/
lemma leadingDerivative_k7_neg :
    leadingDerivative k7Scale < 0 := by
  rw [leadingDerivative, k7Scale_eq]
  norm_num

/-- The derivative signs at the new and previous scales bracket a critical
point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ∧
      leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the Forty-Seven scale. -/
lemma scale_lt_prev_scale :
    (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) := by
  norm_num

/-- The new scale, the `k = 7` intermediate fraction, and the Forty-Seven
scale are strictly increasing. -/
lemma new_lt_k7_lt_prev :
    (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) < k7Scale ∧ k7Scale < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) := by
  constructor
  · rw [k7Scale_eq]; norm_num
  · rw [k7Scale_eq]; norm_num

lemma k7_derivative_bracket :
    0 < leadingDerivative (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ∧
      leadingDerivative k7Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k7_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient
`6`) from the Forty-Seven and Forty-Six convergents. -/
lemma scale_recurrence_num :
    (67673998775872929652125607789931672548083 : ℤ) = 6 * 11186308408509909343186853923038913100144 + 556148324813473593004484251698193947219 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient
`6`) from the Forty-Seven and Forty-Six convergents. -/
lemma scale_recurrence_den :
    (61782609006628820837279315769722874158456 : ℤ) = 6 * 10212479403196272256239988395600945896261 + 507732587451187299839385396117198780890 := by
  norm_num

/-- The new and Forty-Seven continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (67673998775872929652125607789931672548083 : ℤ) * 10212479403196272256239988395600945896261 - 11186308408509909343186853923038913100144 * 61782609006628820837279315769722874158456 = -1 := by
  norm_num

/-- The new and Forty-Six continued-fraction scales have determinant `6`. -/
lemma scale_determinant_fortySix :
    (67673998775872929652125607789931672548083 : ℤ) * 507732587451187299839385396117198780890 - 556148324813473593004484251698193947219 * 61782609006628820837279315769722874158456 = 6 := by
  norm_num

/-- The `k = 7` intermediate fraction is the sum of the new and Forty-Seven
convergents. -/
lemma k7_num_eq :
    (78860307184382838995312461712970585648227 : ℤ) = 67673998775872929652125607789931672548083 + 11186308408509909343186853923038913100144 := by
  norm_num

lemma k7_den_eq :
    (71995088409825093093519304165323820054717 : ℤ) = 61782609006628820837279315769722874158456 + 10212479403196272256239988395600945896261 := by
  norm_num

/-- Combined exact certificate for partial quotient `6`: recurrence,
determinants, derivative signs, and strict ordering. -/
theorem partial_quotient_six_certificate :
    (67673998775872929652125607789931672548083 : ℤ) = 6 * 11186308408509909343186853923038913100144 + 556148324813473593004484251698193947219 ∧
      (61782609006628820837279315769722874158456 : ℤ) = 6 * 10212479403196272256239988395600945896261 + 507732587451187299839385396117198780890 ∧
      (67673998775872929652125607789931672548083 : ℤ) * 10212479403196272256239988395600945896261 - 11186308408509909343186853923038913100144 * 61782609006628820837279315769722874158456 = -1 ∧
      (67673998775872929652125607789931672548083 : ℤ) * 507732587451187299839385396117198780890 - 556148324813473593004484251698193947219 * 61782609006628820837279315769722874158456 = 6 ∧
      0 < leadingDerivative (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ∧
      leadingDerivative k7Scale < 0 ∧
      leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 ∧
      (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) < k7Scale ∧
      k7Scale < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    scale_determinant_fortySix, leadingDerivative_new_pos,
    leadingDerivative_k7_neg, leadingDerivative_prev_neg,
    new_lt_k7_lt_prev.1, new_lt_k7_lt_prev.2⟩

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
lemma leadingDerivative_pos_of_new_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous Forty-Seven scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square bracketed by
the new (lower) and previous Forty-Seven (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_prev_sq_le hle'
    linarith

/-- The leading derivative is negative at every scale with `s²` at least the
`k = 7` intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k7_sq_le {s : ℝ}
    (hs : k7Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k7Scale ^ 2 < s ^ 2
  · have hk7Sq : leadingDerivativeSq (k7Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k7_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk7Sq
  · have heq : s ^ 2 = k7Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k7_neg

/-- Every critical point of the leading polynomial has its square strictly
between the new `k = 6` intermediate fraction and the `k = 7` intermediate
fraction. -/
theorem critical_sq_bracket_k7 {s : ℝ} (hroot : leadingDerivative s = 0) :
    (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ^ 2 < s ^ 2 ∧ s ^ 2 < k7Scale ^ 2 := by
  constructor
  · exact (critical_sq_bracket hroot).1
  · by_contra hle
    have hle' : k7Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k7_sq_le hle'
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

/-- The rescaled eighth-moment minorant gives the leading-coefficient bound at
every horizon at least two. -/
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

/-- The new convergent strictly improves the previous Forty-Seven walk
constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `6`, and the new
scale strictly improves the Forty-Seven walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144.walkConstant <
        walkConstant :=
  ⟨scale_lt_prev_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous Forty-Seven
one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144.policyConstant_eq,
      policyConstant_eq]
  have h := prev_walkConstant_lt_walkConstant
  linarith

/-- **A further improved explicit two-person lower bound for every no-lot
rule.** For every policy and every horizon, some valid play of exactly `n`
choices leaves one person short by at least `policyConstant * G * sqrt n`. -/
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
    (55159761423967321131141512228782347120687831740302284001209420480121387011218058240205252016771336548941468080485989494017553408722710780228293613012500934333986602763899502447969285500354504236898170982270615125972397824074936167699849478718456126740836298981730787283376359686802115182757 / 87963737524421205775151070055630667782727166910687609880988203023090133416732250100501379475421628279887936705014386034304793795898662336981646558004815690594892063900182194420685457263824263485508695206940602840934611719677603870014483663106712577585827697035201072883423751881969211801600 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (55159761423967321131141512228782347120687831740302284001209420480121387011218058240205252016771336548941468080485989494017553408722710780228293613012500934333986602763899502447969285500354504236898170982270615125972397824074936167699849478718456126740836298981730787283376359686802115182757 / 351854950097684823100604280222522671130908667642750439523952812092360533666929000402005517901686513119551746820057544137219175183594649347926586232019262762379568255600728777682741829055297053942034780827762411363738446878710415480057934652426850310343310788140804291533695007527876847206400 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (55159761423967321131141512228782347120687831740302284001209420480121387011218058240205252016771336548941468080485989494017553408722710780228293613012500934333986602763899502447969285500354504236898170982270615125972397824074936167699849478718456126740836298981730787283376359686802115182757 / 351854950097684823100604280222522671130908667642750439523952812092360533666929000402005517901686513119551746820057544137219175183594649347926586232019262762379568255600728777682741829055297053942034780827762411363738446878710415480057934652426850310343310788140804291533695007527876847206400 : ℝ) := by
  norm_num

/-- The literal walk constant is strictly greater than `3 / 5`. -/
theorem three_fifths_lt_explicit_walkConstant :
    (3 / 5 : ℝ) <
      (55159761423967321131141512228782347120687831740302284001209420480121387011218058240205252016771336548941468080485989494017553408722710780228293613012500934333986602763899502447969285500354504236898170982270615125972397824074936167699849478718456126740836298981730787283376359686802115182757 / 87963737524421205775151070055630667782727166910687609880988203023090133416732250100501379475421628279887936705014386034304793795898662336981646558004815690594892063900182194420685457263824263485508695206940602840934611719677603870014483663106712577585827697035201072883423751881969211801600 : ℝ) := by
  norm_num

/-- Complete exact verification package for the Forty-Eight scale:
determinants, derivative signs, strict improvement of the walk and policy
constants, and the explicit finite-horizon lower bound. -/
theorem scale_forty_eight_verification :
    ((67673998775872929652125607789931672548083 : ℤ) * 10212479403196272256239988395600945896261 - 11186308408509909343186853923038913100144 * 61782609006628820837279315769722874158456 = -1 ∧
      (67673998775872929652125607789931672548083 : ℤ) * 507732587451187299839385396117198780890 - 556148324813473593004484251698193947219 * 61782609006628820837279315769722874158456 = 6 ∧
      0 < leadingDerivative (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ∧
      leadingDerivative k7Scale < 0 ∧
      leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144.walkConstant < walkConstant ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale11186308408509909343186853923038913100144.policyConstant < policyConstant ∧
      (∀ n : ℕ, walkConstant * Real.sqrt n ≤ walk n 0)) :=
  ⟨scale_determinant, scale_determinant_fortySix, leadingDerivative_new_pos,
    leadingDerivative_k7_neg, leadingDerivative_prev_neg,
    prev_walkConstant_lt_walkConstant, prev_policyConstant_lt_policyConstant,
    walkConstant_mul_sqrt_le_walk⟩

end SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083
