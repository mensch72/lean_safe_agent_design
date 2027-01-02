import Trial.Rules.RoughCapFourLedgerWalkThirtySix32827920610120088395758583526493559

/-!
# Scale Thirty-Seven for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (56787840202890095734904477235297399 / 51844149762832151742993554189829107) / sqrt n`.

This convergent is the mediant of the Thirty-Six and Thirty-Five convergents:
`p = p(Thirty-Six) + p(Thirty-Five)` and similarly for `q`, so the recurrence
has partial quotient `1`.  Its determinant with Thirty-Six is `+1` (and with
Thirty-Five is `-1`).  The derivative of the leading polynomial is negative at
the new (upper) scale and positive at Thirty-Six and at the next intermediate
fraction `89615760813010184130663060761790958 / 81814221285763811170071833227483693`,
which is the mediant of the new and Thirty-Six scales.  The unique positive
critical point lies strictly between that intermediate fraction and the new
scale, confirming that the partial quotient is exactly `1` (not assumed from
an approximate expansion).  The new convergent strictly improves the
Thirty-Six walk constant.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-Six walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale56787840202890095734904477235297399

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 56787840202890095734904477235297399 / 51844149762832151742993554189829107

/-- The next intermediate fraction toward the Thirty-Six convergent, used to
certify that the partial quotient is exactly `1`. -/
noncomputable def k3Scale : ℝ := 89615760813010184130663060761790958 / 81814221285763811170071833227483693

/-- The leading coefficient at scale
`a = (56787840202890095734904477235297399 / 51844149762832151742993554189829107) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (16160580836271564773569416292072683145581121777807911299477888877522440017179520810279965724350016135303088246050846078188884070633256030417657046307951522965273736017276725828757689787466120235906403279473976712802998846335483026156251542023946709 / 25771414781832459094448368980905840549891285707286733943385820606423427010045644272101926375419112296092926704423244004778654610267297313223067697739082611644445882111070030045997227925270655579702853009637421892706102863070775575714224163707980800 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (16160580836271564773569416292072683145581121777807911299477888877522440017179520810279965724350016135303088246050846078188884070633256030417657046307951522965273736017276725828757689787466120235906403279473976712802998846335483026156251542023946709 / 103085659127329836377793475923623362199565142829146935773543282425693708040182577088407705501676449184371706817692976019114618441069189252892270790956330446577783528444280120183988911701082622318811412038549687570824411452283102302856896654831923200 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (1703468502285644799794115826113881516387945177322031745398637143471283396942695708243116067381760352145842108142812738547850828888367585067618218548198908090079014101084142246670400111839962284699627447072315483655373298851946214672862281838011257 / 6442853695458114773612092245226460137472821426821683485846455151605856752511411068025481593854778074023231676105811001194663652566824328305766924434770652911111470527767507511499306981317663894925713252409355473176525715767693893928556040926995200 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-714087555415515179830310899075485534863700188935126189059050825626392183055582560017619231512029796700701717409134606281214787442609233972263856934060491592931673851768953068231426330386242326603773882332425869679427126187576372829219235251244233 / 1288570739091622954722418449045292027494564285364336697169291030321171350502282213605096318770955614804646335221162200238932730513364865661153384886954130582222294105553501502299861396263532778985142650481871094635305143153538778785711208185399040 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (32376983392824210720381261087714354506442084613348822142217738411561036942415054318727092588603651562869003739612523729533190377069509171987585113177502850784721571154338278937859287887343471757998879227703354533107967771954080329466399787070583 / 64428536954581147736120922452264601374728214268216834858464551516058567525114110680254815938547780740232316761058110011946636525668243283057669244347706529111114705277675075114993069813176638949257132524093554731765257157676938939285560409269952 : ℝ)

lemma scale_eq : scale = (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) := rfl

lemma k3Scale_eq : k3Scale = (89615760813010184130663060761790958 / 81814221285763811170071833227483693 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (16160580836271564773569416292072683145581121777807911299477888877522440017179520810279965724350016135303088246050846078188884070633256030417657046307951522965273736017276725828757689787466120235906403279473976712802998846335483026156251542023946709 / 25771414781832459094448368980905840549891285707286733943385820606423427010045644272101926375419112296092926704423244004778654610267297313223067697739082611644445882111070030045997227925270655579702853009637421892706102863070775575714224163707980800 : ℝ) := rfl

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

/-- The leading polynomial is decreasing at the new (upper)
continued-fraction scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Thirty-Six)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is positive at the next intermediate fraction, so
the critical point lies above that fraction. -/
lemma leadingDerivative_k3_pos :
    0 < leadingDerivative k3Scale := by
  rw [leadingDerivative, k3Scale_eq]
  norm_num

/-- The derivative is negative at the new scale and positive at the previous
(Thirty-Six) scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) < 0 ∧
      0 < leadingDerivative (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) :=
  ⟨leadingDerivative_new_neg, leadingDerivative_prev_pos⟩

/-- The new scale is strictly greater than the previous (Thirty-Six) scale. -/
lemma new_scale_gt_prev :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) := by
  norm_num

/-- The intermediate fraction lies strictly between the previous (Thirty-Six)
scale and the new scale. -/
lemma prev_lt_k3_lt_new :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) < k3Scale ∧
      k3Scale < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) := by
  constructor
  · rw [k3Scale_eq]; norm_num
  · rw [k3Scale_eq]; norm_num

lemma k3_derivative_bracket :
    leadingDerivative (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) < 0 ∧
      0 < leadingDerivative k3Scale :=
  ⟨leadingDerivative_new_neg, leadingDerivative_k3_pos⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Thirty-Six and Thirty-Five convergents. -/
lemma scale_recurrence_num :
    (56787840202890095734904477235297399 : ℤ) = 1 * 32827920610120088395758583526493559 + 23959919592770007339145893708803840 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Thirty-Six and Thirty-Five convergents. -/
lemma scale_recurrence_den :
    (51844149762832151742993554189829107 : ℤ) = 1 * 29970071522931659427078279037654586 + 21874078239900492315915275152174521 := by
  norm_num

/-- The new and Thirty-Six continued-fraction scales have determinant `+1`. -/
lemma scale_determinant :
    (56787840202890095734904477235297399 : ℤ) * 29970071522931659427078279037654586 - 32827920610120088395758583526493559 * 51844149762832151742993554189829107 = 1 := by
  norm_num

/-- The new and Thirty-Five continued-fraction scales have determinant `-1`. -/
lemma scale_determinant_thirtyFive :
    (56787840202890095734904477235297399 : ℤ) * 21874078239900492315915275152174521 - 23959919592770007339145893708803840 * 51844149762832151742993554189829107 = -1 := by
  norm_num

/-- The next intermediate fraction is the mediant of the new and Thirty-Six
convergents. -/
lemma k3_num_eq :
    (89615760813010184130663060761790958 : ℤ) = 56787840202890095734904477235297399 + 32827920610120088395758583526493559 := by
  norm_num

lemma k3_den_eq :
    (81814221285763811170071833227483693 : ℤ) = 51844149762832151742993554189829107 + 29970071522931659427078279037654586 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinants, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (56787840202890095734904477235297399 : ℤ) = 1 * 32827920610120088395758583526493559 + 23959919592770007339145893708803840 ∧
      (51844149762832151742993554189829107 : ℤ) = 1 * 29970071522931659427078279037654586 + 21874078239900492315915275152174521 ∧
      (56787840202890095734904477235297399 : ℤ) * 29970071522931659427078279037654586 - 32827920610120088395758583526493559 * 51844149762832151742993554189829107 = 1 ∧
      (56787840202890095734904477235297399 : ℤ) * 21874078239900492315915275152174521 - 23959919592770007339145893708803840 * 51844149762832151742993554189829107 = -1 ∧
      leadingDerivative (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) < 0 ∧
      0 < leadingDerivative k3Scale ∧
      (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) < k3Scale ∧
      k3Scale < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    scale_determinant_thirtyFive, leadingDerivative_new_neg,
    leadingDerivative_k3_pos, prev_lt_k3_lt_new.1, prev_lt_k3_lt_new.2⟩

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
    (hs : (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
next intermediate fraction squared. -/
lemma leadingDerivative_pos_of_k3_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ k3Scale ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < k3Scale ^ 2
  · have hk3Sq : 0 < leadingDerivativeSq (k3Scale ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k3_pos
    exact hk3Sq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = k3Scale ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k3_pos

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Thirty-Six) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every critical point of the leading polynomial has its square in the bracket
between the next intermediate fraction and the new scale. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    k3Scale ^ 2 < s ^ 2 ∧ s ^ 2 < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k3Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k3_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
    linarith

/-- Every critical point of the leading polynomial also has its square strictly
between the previous (Thirty-Six) scale and the new scale. -/
theorem critical_sq_bracket_prev {s : ℝ} (hroot : leadingDerivative s = 0) :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ^ 2 := by
  constructor
  · have hk3 := (critical_sq_bracket hroot).1
    have h36k3 : (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) ^ 2 < k3Scale ^ 2 := by
      rw [k3Scale_eq]
      norm_num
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
`32827920610120088395758583526493559 / 29970071522931659427078279037654586` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale32827920610120088395758583526493559.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale32827920610120088395758583526493559.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale32827920610120088395758583526493559.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Thirty-Six walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (32827920610120088395758583526493559 / 29970071522931659427078279037654586 : ℝ) < (56787840202890095734904477235297399 / 51844149762832151742993554189829107 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale32827920610120088395758583526493559.walkConstant < walkConstant :=
  ⟨new_scale_gt_prev, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`32827920610120088395758583526493559 / 29970071522931659427078279037654586` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale32827920610120088395758583526493559.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale32827920610120088395758583526493559.policyConstant_eq,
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
    (16160580836271564773569416292072683145581121777807911299477888877522440017179520810279965724350016135303088246050846078188884070633256030417657046307951522965273736017276725828757689787466120235906403279473976712802998846335483026156251542023946709 / 25771414781832459094448368980905840549891285707286733943385820606423427010045644272101926375419112296092926704423244004778654610267297313223067697739082611644445882111070030045997227925270655579702853009637421892706102863070775575714224163707980800 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (16160580836271564773569416292072683145581121777807911299477888877522440017179520810279965724350016135303088246050846078188884070633256030417657046307951522965273736017276725828757689787466120235906403279473976712802998846335483026156251542023946709 / 103085659127329836377793475923623362199565142829146935773543282425693708040182577088407705501676449184371706817692976019114618441069189252892270790956330446577783528444280120183988911701082622318811412038549687570824411452283102302856896654831923200 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < (16160580836271564773569416292072683145581121777807911299477888877522440017179520810279965724350016135303088246050846078188884070633256030417657046307951522965273736017276725828757689787466120235906403279473976712802998846335483026156251542023946709 / 103085659127329836377793475923623362199565142829146935773543282425693708040182577088407705501676449184371706817692976019114618441069189252892270790956330446577783528444280120183988911701082622318811412038549687570824411452283102302856896654831923200 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale56787840202890095734904477235297399
