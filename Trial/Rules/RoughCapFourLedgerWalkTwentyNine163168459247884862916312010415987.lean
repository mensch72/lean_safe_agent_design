import Trial.Rules.RoughCapFourLedgerWalkTwentyEight119908343269949249954602532813833

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (163168459247884862916312010415987 / 148963757163411157751646613783455) / sqrt n`.

This convergent has partial quotient `1` from the Twenty-Eight and Twenty-Seven
convergents.  The exact integer certificates are
`p = 1 * p(Twenty-Eight) + p(Twenty-Seven)`,
`q = 1 * q(Twenty-Eight) + q(Twenty-Seven)` and determinant `+1`.
The derivative of the leading polynomial is negative at the new (higher) scale,
which is the `k = 1` intermediate fraction between the Twenty-Seven and
Twenty-Eight scales, while it is positive at the `k = 2` intermediate fraction
`283076802517834112870914543229820 / 258433426798495427435207917549223` and at the Twenty-Eight scale.  Thus the unique positive
critical point lies strictly between the `k = 2` and `k = 1` intermediate
fractions, confirming that the next partial quotient is exactly `1` (not
assumed from an approximate expansion).

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Twenty-Eight walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale163168459247884862916312010415987

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 163168459247884862916312010415987 / 148963757163411157751646613783455

/-- The `k = 2` intermediate fraction between the Twenty-Eight and Twenty-Seven
convergents, used to certify that the next partial quotient is exactly `1`. -/
noncomputable def k2Scale : ℝ := 283076802517834112870914543229820 / 258433426798495427435207917549223

/-- The leading coefficient at scale
`a = (163168459247884862916312010415987 / 148963757163411157751646613783455) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (69677366127214526217312135357343363188793602722954526455376654375755637489809390988560463841017135559317869061934265378175039228679351209615112885773155925685033307959942847263403736699000812060061226047874088160869301431858359 / 111115084387296943173607078160738471392158650625191653161940993656934366532390140476938643600058201904383464561972120074279084970356474023534636347279496838106100380087623372220552269462298333054054398067862009575745279632000000 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (69677366127214526217312135357343363188793602722954526455376654375755637489809390988560463841017135559317869061934265378175039228679351209615112885773155925685033307959942847263403736699000812060061226047874088160869301431858359 / 444460337549187772694428312642953885568634602500766612647763974627737466129560561907754574400232807617533858247888480297116339881425896094138545389117987352424401520350493488882209077849193332216217592271448038302981118528000000 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (7344612159826215652704250538141720555685583683553509022477867921890548865441401418736820584242341374048562879642006557415475146325981847350415652572435573050907289497619759097648600491847346968819659960019256904391276632246531 / 27778771096824235793401769540184617848039662656297913290485248414233591633097535119234660900014550476095866140493030018569771242589118505883659086819874209526525095021905843055138067365574583263513599516965502393936319908000000 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-76970841193251435033154871304548190676753494011750845043158637151055299745304564069449303824766330604000092505852815687685639695907075626951229148077504119511126313634551483316697316573499616377825017951340208661023184218746427 / 138893855484121178967008847700923089240198313281489566452426242071167958165487675596173304500072752380479330702465150092848856212945592529418295434099371047632625475109529215275690336827872916317567997584827511969681599540000000 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (52348279174159064948828203478092223590693532449046274849411533832078252597843432936141225793395991001633790179005549232796633818699592620554320005797602330981564516228710621617211329810780045205832284773599290645097537340011211 / 104170391613090884225256635775692316930148734961117174839319681553375968624115756697129978375054564285359498026848862569636642159709194397063721575574528285724469106332146911456767752620904687238175998188620633977261199655000000 : ℝ)

lemma scale_eq : scale = (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) := rfl

lemma k2Scale_eq : k2Scale = (283076802517834112870914543229820 / 258433426798495427435207917549223 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (69677366127214526217312135357343363188793602722954526455376654375755637489809390988560463841017135559317869061934265378175039228679351209615112885773155925685033307959942847263403736699000812060061226047874088160869301431858359 / 111115084387296943173607078160738471392158650625191653161940993656934366532390140476938643600058201904383464561972120074279084970356474023534636347279496838106100380087623372220552269462298333054054398067862009575745279632000000 : ℝ) := rfl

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

/-- The leading polynomial is decreasing at the new (higher)
continued-fraction scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Twenty-Eight)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is also increasing at the `k = 2` intermediate
fraction, so the critical point lies above that fraction. -/
lemma leadingDerivative_k2_pos :
    0 < leadingDerivative k2Scale := by
  rw [leadingDerivative, k2Scale_eq]
  norm_num

/-- The derivative is positive at the previous scale and negative at the new
scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ∧
      leadingDerivative (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The previous (Twenty-Eight) scale is strictly smaller than the new scale,
so the two derivative signs bracket the critical point in increasing order. -/
lemma prev_scale_lt_scale :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) := by
  norm_num

/-- The new scale is the `k = 1` intermediate fraction and `k2Scale` is the
`k = 2` intermediate fraction; the critical point is bracketed above `k2Scale`
and `k2Scale` lies strictly between the previous scale and the new scale. -/
lemma prev_lt_k2_lt_new :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) < k2Scale ∧
      k2Scale < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) := by
  constructor
  · rw [k2Scale_eq]; norm_num
  · rw [k2Scale_eq]; norm_num

lemma k2_derivative_bracket :
    0 < leadingDerivative k2Scale ∧
      leadingDerivative (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) < 0 :=
  ⟨leadingDerivative_k2_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Twenty-Eight and Twenty-Seven convergents. -/
lemma scale_recurrence_num :
    (163168459247884862916312010415987 : ℤ) = 1 * 119908343269949249954602532813833 + 43260115977935612961709477602154 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Twenty-Eight and Twenty-Seven convergents. -/
lemma scale_recurrence_den :
    (148963757163411157751646613783455 : ℤ) = 1 * 109469669635084269683561303765768 + 39494087528326888068085310017687 := by
  norm_num

/-- The new and Twenty-Eight continued-fraction scales have determinant `+1`. -/
lemma scale_determinant :
    (163168459247884862916312010415987 : ℤ) * 109469669635084269683561303765768 - 119908343269949249954602532813833 * 148963757163411157751646613783455 = 1 := by
  norm_num

/-- The `k = 2` intermediate fraction is the sum of the new and Twenty-Eight
convergents. -/
lemma k2_num_eq :
    (283076802517834112870914543229820 : ℤ) = 163168459247884862916312010415987 + 119908343269949249954602532813833 := by
  norm_num

lemma k2_den_eq :
    (258433426798495427435207917549223 : ℤ) = 148963757163411157751646613783455 + 109469669635084269683561303765768 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (163168459247884862916312010415987 : ℤ) = 1 * 119908343269949249954602532813833 + 43260115977935612961709477602154 ∧
      (148963757163411157751646613783455 : ℤ) = 1 * 109469669635084269683561303765768 + 39494087528326888068085310017687 ∧
      (163168459247884862916312010415987 : ℤ) * 109469669635084269683561303765768 - 119908343269949249954602532813833 * 148963757163411157751646613783455 = 1 ∧
      leadingDerivative (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) < 0 ∧
      0 < leadingDerivative k2Scale ∧
      (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) < k2Scale ∧
      k2Scale < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_neg, leadingDerivative_k2_pos,
    prev_lt_k2_lt_new.1, prev_lt_k2_lt_new.2⟩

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

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Twenty-Eight) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every critical point of the leading polynomial has its square in the bracket
between the previous (Twenty-Eight) and new (higher) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
    linarith

/-- The leading derivative is positive at every scale with `s²` at most the
`k = 2` intermediate fraction squared. -/
lemma leadingDerivative_pos_of_k2_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ k2Scale ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < k2Scale ^ 2
  · have hk2Sq : 0 < leadingDerivativeSq (k2Scale ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k2_pos
    exact hk2Sq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = k2Scale ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k2_pos

/-- Every critical point of the leading polynomial has its square between the
`k = 2` intermediate fraction and the new `k = 1` intermediate fraction. -/
theorem critical_sq_bracket_k2 {s : ℝ} (hroot : leadingDerivative s = 0) :
    k2Scale ^ 2 < s ^ 2 ∧
      s ^ 2 < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k2Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k2_sq_le hle'
    linarith
  · exact (critical_sq_bracket hroot).2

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
`119908343269949249954602532813833 / 109469669635084269683561303765768` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale119908343269949249954602532813833.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale119908343269949249954602532813833.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale119908343269949249954602532813833.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Twenty-Eight walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale119908343269949249954602532813833.walkConstant < walkConstant :=
  ⟨prev_scale_lt_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`119908343269949249954602532813833 / 109469669635084269683561303765768` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale119908343269949249954602532813833.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale119908343269949249954602532813833.policyConstant_eq,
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
    (69677366127214526217312135357343363188793602722954526455376654375755637489809390988560463841017135559317869061934265378175039228679351209615112885773155925685033307959942847263403736699000812060061226047874088160869301431858359 / 111115084387296943173607078160738471392158650625191653161940993656934366532390140476938643600058201904383464561972120074279084970356474023534636347279496838106100380087623372220552269462298333054054398067862009575745279632000000 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (69677366127214526217312135357343363188793602722954526455376654375755637489809390988560463841017135559317869061934265378175039228679351209615112885773155925685033307959942847263403736699000812060061226047874088160869301431858359 / 444460337549187772694428312642953885568634602500766612647763974627737466129560561907754574400232807617533858247888480297116339881425896094138545389117987352424401520350493488882209077849193332216217592271448038302981118528000000 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (69677366127214526217312135357343363188793602722954526455376654375755637489809390988560463841017135559317869061934265378175039228679351209615112885773155925685033307959942847263403736699000812060061226047874088160869301431858359 / 444460337549187772694428312642953885568634602500766612647763974627737466129560561907754574400232807617533858247888480297116339881425896094138545389117987352424401520350493488882209077849193332216217592271448038302981118528000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale163168459247884862916312010415987
