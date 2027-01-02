import Trial.Rules.RoughCapFourLedgerWalkTwentyNine163168459247884862916312010415987

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (772582180261488701619850574477781 / 705324698288728900690147758899588) / sqrt n`.

This convergent has partial quotient `4` from the Twenty-Nine and Twenty-Eight
convergents.  The exact integer certificates are
`p = 4 * p(Twenty-Nine) + p(Twenty-Eight)`,
`q = 4 * q(Twenty-Nine) + q(Twenty-Eight)` and determinant `-1`.
The derivative of the leading polynomial is positive at the new (lower) scale,
which is the `k = 4` intermediate fraction between the Twenty-Eight and
Twenty-Nine scales, while it is negative at the `k = 5` intermediate fraction
`935750639509373564536162584893768 / 854288455452140058441794372683043` and at the Twenty-Nine scale.  Thus the unique positive
critical point lies strictly between the `k = 4` and `k = 5` intermediate
fractions, confirming that the next partial quotient is exactly `4` (not
assumed from an approximate expansion).

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Twenty-Nine walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale772582180261488701619850574477781

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 772582180261488701619850574477781 / 705324698288728900690147758899588

/-- The `k = 5` intermediate fraction between the Twenty-Nine and Twenty-Eight
convergents, used to certify that the next partial quotient is exactly `4`. -/
noncomputable def k5Scale : ℝ := 935750639509373564536162584893768 / 854288455452140058441794372683043

/-- The leading coefficient at scale
`a = (772582180261488701619850574477781 / 705324698288728900690147758899588) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (1394062717737298573689596191742485467263771854115870773414882654835270028729950482072601711577069543923990563941586424395865677239408582981828722658626491173855293246845562667454419808132163265689752078986787288774528906679202671230371 / 2223123592814212229810146535139279825729717523207197116529087623486944993582795374815171310469960036077811831563319399313568857745634688762413977671109692176102344135600377977164870525092578759525425679856693028427434291157275980595200 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (1394062717737298573689596191742485467263771854115870773414882654835270028729950482072601711577069543923990563941586424395865677239408582981828722658626491173855293246845562667454419808132163265689752078986787288774528906679202671230371 / 8892494371256848919240586140557119302918870092828788466116350493947779974331181499260685241879840144311247326253277597254275430982538755049655910684438768704409376542401511908659482100370315038101702719426772113709737164629103922380800 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (146946570419438733881130875248738777614661739638742909498267019582144091397978921508994075856262876643979058283218308678855898702100022050333372061235154530298010389177280047882932990674836645952269314175103518427651644076059166340093 / 555780898203553057452536633784819956432429380801799279132271905871736248395698843703792827617490009019452957890829849828392214436408672190603494417777423044025586033900094494291217631273144689881356419964173257106858572789318995148800 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-61599446721037932614907693829704139205798341617230325407530665399629206638393313938026764781499537486415388684872909992365398128324054887576346807779017107286196320408909262279307643835417491141833337679983036080255162670585880500227 / 111156179640710611490507326756963991286485876160359855826454381174347249679139768740758565523498001803890591578165969965678442887281734438120698883555484608805117206780018898858243526254628937976271283992834651421371714557863799029760 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (2792940793280868239828663832830978290267900056266715941393213318907744400323037684504015068905203682641913240295153184915020574615115450957580026504276183136951503755979158704306073770099619004873325541465336830592963406495817134637 / 5557808982035530574525366337848199564324293808017992791322719058717362483956988437037928276174900090194529578908298498283922144364086721906034944177774230440255860339000944942912176312731446898813564199641732571068585727893189951488 : ℝ)

lemma scale_eq : scale = (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) := rfl

lemma k5Scale_eq : k5Scale = (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (1394062717737298573689596191742485467263771854115870773414882654835270028729950482072601711577069543923990563941586424395865677239408582981828722658626491173855293246845562667454419808132163265689752078986787288774528906679202671230371 / 2223123592814212229810146535139279825729717523207197116529087623486944993582795374815171310469960036077811831563319399313568857745634688762413977671109692176102344135600377977164870525092578759525425679856693028427434291157275980595200 : ℝ) := rfl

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

/-- The leading polynomial is increasing at the new (lower)
continued-fraction scale. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous (Twenty-Nine)
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is also decreasing at the `k = 5` intermediate
fraction, so the critical point lies below that fraction. -/
lemma leadingDerivative_k5_neg :
    leadingDerivative k5Scale < 0 := by
  rw [leadingDerivative, k5Scale_eq]
  norm_num

/-- The derivative is positive at the new scale and negative at the previous
scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ∧
      leadingDerivative (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the Twenty-Nine scale, so the two
derivative signs bracket the critical point in increasing order. -/
lemma scale_lt_prev_scale :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) := by
  norm_num

/-- The new scale is the `k = 4` intermediate fraction and `k5Scale` is the
`k = 5` intermediate fraction; the critical point is bracketed below `k5Scale`
and `k5Scale` lies strictly between the new scale and the previous scale. -/
lemma new_lt_k5_lt_prev :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < k5Scale ∧
      k5Scale < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) := by
  constructor
  · rw [k5Scale_eq]; norm_num
  · rw [k5Scale_eq]; norm_num

lemma k5_derivative_bracket :
    0 < leadingDerivative (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ∧
      leadingDerivative k5Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k5_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 4)
from the Twenty-Nine and Twenty-Eight convergents. -/
lemma scale_recurrence_num :
    (772582180261488701619850574477781 : ℤ) = 4 * 163168459247884862916312010415987 + 119908343269949249954602532813833 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 4)
from the Twenty-Nine and Twenty-Eight convergents. -/
lemma scale_recurrence_den :
    (705324698288728900690147758899588 : ℤ) = 4 * 148963757163411157751646613783455 + 109469669635084269683561303765768 := by
  norm_num

/-- The new and Twenty-Nine continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (772582180261488701619850574477781 : ℤ) * 148963757163411157751646613783455 - 163168459247884862916312010415987 * 705324698288728900690147758899588 = -1 := by
  norm_num

/-- The `k = 5` intermediate fraction is the sum of the new and Twenty-Nine
convergents. -/
lemma k5_num_eq :
    (935750639509373564536162584893768 : ℤ) = 772582180261488701619850574477781 + 163168459247884862916312010415987 := by
  norm_num

lemma k5_den_eq :
    (854288455452140058441794372683043 : ℤ) = 705324698288728900690147758899588 + 148963757163411157751646613783455 := by
  norm_num

/-- Combined exact certificate for the partial quotient `4`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_four_certificate :
    (772582180261488701619850574477781 : ℤ) = 4 * 163168459247884862916312010415987 + 119908343269949249954602532813833 ∧
      (705324698288728900690147758899588 : ℤ) = 4 * 148963757163411157751646613783455 + 109469669635084269683561303765768 ∧
      (772582180261488701619850574477781 : ℤ) * 148963757163411157751646613783455 - 163168459247884862916312010415987 * 705324698288728900690147758899588 = -1 ∧
      0 < leadingDerivative (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ∧
      leadingDerivative k5Scale < 0 ∧
      (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < k5Scale ∧
      k5Scale < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_pos, leadingDerivative_k5_neg,
    new_lt_k5_lt_prev.1, new_lt_k5_lt_prev.2⟩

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
    (hs : s ^ 2 ≤ (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous (Twenty-Nine) scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the new (lower) and Twenty-Nine (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_prev_sq_le hle'
    linarith

/-- The leading derivative is negative at every scale with `s²` at least the
`k = 5` intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k5_sq_le {s : ℝ}
    (hs : k5Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k5Scale ^ 2 < s ^ 2
  · have hk5Sq : leadingDerivativeSq (k5Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k5_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk5Sq
  · have heq : s ^ 2 = k5Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k5_neg

/-- Every critical point of the leading polynomial has its square between the
new `k = 4` intermediate fraction and the `k = 5` intermediate fraction. -/
theorem critical_sq_bracket_k5 {s : ℝ} (hroot : leadingDerivative s = 0) :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < k5Scale ^ 2 := by
  constructor
  · exact (critical_sq_bracket hroot).1
  · by_contra hle
    have hle' : k5Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k5_sq_le hle'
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
`163168459247884862916312010415987 / 148963757163411157751646613783455` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale163168459247884862916312010415987.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale163168459247884862916312010415987.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale163168459247884862916312010415987.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `4`, and the new
scale strictly improves the Twenty-Nine walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale163168459247884862916312010415987.walkConstant < walkConstant :=
  ⟨scale_lt_prev_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`163168459247884862916312010415987 / 148963757163411157751646613783455` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale163168459247884862916312010415987.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale163168459247884862916312010415987.policyConstant_eq,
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
    (1394062717737298573689596191742485467263771854115870773414882654835270028729950482072601711577069543923990563941586424395865677239408582981828722658626491173855293246845562667454419808132163265689752078986787288774528906679202671230371 / 2223123592814212229810146535139279825729717523207197116529087623486944993582795374815171310469960036077811831563319399313568857745634688762413977671109692176102344135600377977164870525092578759525425679856693028427434291157275980595200 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (1394062717737298573689596191742485467263771854115870773414882654835270028729950482072601711577069543923990563941586424395865677239408582981828722658626491173855293246845562667454419808132163265689752078986787288774528906679202671230371 / 8892494371256848919240586140557119302918870092828788466116350493947779974331181499260685241879840144311247326253277597254275430982538755049655910684438768704409376542401511908659482100370315038101702719426772113709737164629103922380800 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (1394062717737298573689596191742485467263771854115870773414882654835270028729950482072601711577069543923990563941586424395865677239408582981828722658626491173855293246845562667454419808132163265689752078986787288774528906679202671230371 / 8892494371256848919240586140557119302918870092828788466116350493947779974331181499260685241879840144311247326253277597254275430982538755049655910684438768704409376542401511908659482100370315038101702719426772113709737164629103922380800 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale772582180261488701619850574477781
