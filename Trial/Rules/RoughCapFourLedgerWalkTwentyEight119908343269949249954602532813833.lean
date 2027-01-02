import Trial.Rules.RoughCapFourLedgerWalkTwentySeven43260115977935612961709477602154

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (119908343269949249954602532813833 / 109469669635084269683561303765768) / sqrt n`.

This convergent has partial quotient `2` from the Twenty-Seven and Twenty-Six
convergents.  The exact integer certificates are
`p = 2 * p(Twenty-Seven) + p(Twenty-Six)`,
`q = 2 * q(Twenty-Seven) + q(Twenty-Six)` and determinant `-1`.
The derivative of the leading polynomial is positive at the new (lower) scale,
which is the `k = 2` intermediate fraction between the Twenty-Six and
Twenty-Seven scales, while it is negative at the `k = 3` intermediate fraction
`163168459247884862916312010415987 / 148963757163411157751646613783455` and at the Twenty-Seven scale.  Thus the unique positive
critical point lies strictly between the `k = 2` and `k = 3` intermediate
fractions, confirming that the next partial quotient is exactly `2` (not
assumed from an approximate expansion).

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Twenty-Seven walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale119908343269949249954602532813833

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 119908343269949249954602532813833 / 109469669635084269683561303765768

/-- The `k = 3` intermediate fraction between the Twenty-Seven and Twenty-Six
convergents, used to certify that the next partial quotient is exactly `2`. -/
noncomputable def k3Scale : ℝ := 163168459247884862916312010415987 / 148963757163411157751646613783455

/-- The leading coefficient at scale
`a = (119908343269949249954602532813833 / 109469669635084269683561303765768) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (3024233518728979675204911058122703299087443154544695663863401760757991396158454950535516410415069567280848900876401947400573486243004409075554871596085883367243756872835278050173860251579947144781138605532194301257180473834707271 / 4822770740600843784355021726976291733224553452607790937741529838104146585933124309665612728126302841102320913092847985633414045001140619902015298648206243086890440381887560791301899779046890480995091679806772194324382513050419200 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (3024233518728979675204911058122703299087443154544695663863401760757991396158454950535516410415069567280848900876401947400573486243004409075554871596085883367243756872835278050173860251579947144781138605532194301257180473834707271 / 19291082962403375137420086907905166932898213810431163750966119352416586343732497238662450912505211364409283652371391942533656180004562479608061194592824972347561761527550243165207599116187561923980366719227088777297530052201676800 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (318781026183700890842408043165652136414529558610155725916881312036250192138282182910905360483997349655870193804255712243596723479548831166791348729968748777526773472267887066741575789516530679868735213694142373799905906313277241 / 1205692685150210946088755431744072933306138363151947734435382459526036646483281077416403182031575710275580228273211996408353511250285154975503824662051560771722610095471890197825474944761722620248772919951693048581095628262604800 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-133631800878580070396922089547634162294913734708588274645869117842062873417791250946940300679018246168104326049259361356826330496651410884072984324230189247685823438826123503530406371208385241663686628169941654817066638827245671 / 241138537030042189217751086348814586661227672630389546887076491905207329296656215483280636406315142055116045654642399281670702250057030995100764932410312154344522019094378039565094988952344524049754583990338609716219125652520960 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (6058913315302642761876832107420926875676614564868832447439204646916417482939029542049524520017824371531209357881152454951486704854133034136117702983707468156382037917086965474109447838980932685340530170182907511682730955462409 / 12056926851502109460887554317440729333061383631519477344353824595260366464832810774164031820315757102755802282732119964083535112502851549755038246620515607717226100954718901978254749447617226202487729199516930485810956282626048 : ℝ)

lemma scale_eq : scale = (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) := rfl

lemma k3Scale_eq : k3Scale = (163168459247884862916312010415987 / 148963757163411157751646613783455 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (3024233518728979675204911058122703299087443154544695663863401760757991396158454950535516410415069567280848900876401947400573486243004409075554871596085883367243756872835278050173860251579947144781138605532194301257180473834707271 / 4822770740600843784355021726976291733224553452607790937741529838104146585933124309665612728126302841102320913092847985633414045001140619902015298648206243086890440381887560791301899779046890480995091679806772194324382513050419200 : ℝ) := rfl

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
    0 < leadingDerivative (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous (Twenty-Seven)
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is also decreasing at the `k = 3` intermediate
fraction, so the critical point lies below that fraction. -/
lemma leadingDerivative_k3_neg :
    leadingDerivative k3Scale < 0 := by
  rw [leadingDerivative, k3Scale_eq]
  norm_num

/-- The derivative is positive at the new scale and negative at the previous
scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ∧
      leadingDerivative (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the Twenty-Seven scale, so the two
derivative signs bracket the critical point in increasing order. -/
lemma scale_lt_prev_scale :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) < (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) := by
  norm_num

/-- The new scale is the `k = 2` intermediate fraction and `k3Scale` is the
`k = 3` intermediate fraction; the critical point is bracketed below `k3Scale`
and `k3Scale` lies strictly between the new scale and the previous scale. -/
lemma new_lt_k3_lt_prev :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) < k3Scale ∧
      k3Scale < (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) := by
  constructor
  · rw [k3Scale_eq]; norm_num
  · rw [k3Scale_eq]; norm_num

lemma k3_derivative_bracket :
    0 < leadingDerivative (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ∧
      leadingDerivative k3Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k3_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 2)
from the Twenty-Seven and Twenty-Six convergents. -/
lemma scale_recurrence_num :
    (119908343269949249954602532813833 : ℤ) = 2 * 43260115977935612961709477602154 + 33388111314078024031183577609525 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 2)
from the Twenty-Seven and Twenty-Six convergents. -/
lemma scale_recurrence_den :
    (109469669635084269683561303765768 : ℤ) = 2 * 39494087528326888068085310017687 + 30481494578430493547390683730394 := by
  norm_num

/-- The new and Twenty-Seven continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (119908343269949249954602532813833 : ℤ) * 39494087528326888068085310017687 - 43260115977935612961709477602154 * 109469669635084269683561303765768 = -1 := by
  norm_num

/-- The `k = 3` intermediate fraction is the sum of the new and Twenty-Seven
convergents. -/
lemma k3_num_eq :
    (163168459247884862916312010415987 : ℤ) = 119908343269949249954602532813833 + 43260115977935612961709477602154 := by
  norm_num

lemma k3_den_eq :
    (148963757163411157751646613783455 : ℤ) = 109469669635084269683561303765768 + 39494087528326888068085310017687 := by
  norm_num

/-- Combined exact certificate for the partial quotient `2`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_two_certificate :
    (119908343269949249954602532813833 : ℤ) = 2 * 43260115977935612961709477602154 + 33388111314078024031183577609525 ∧
      (109469669635084269683561303765768 : ℤ) = 2 * 39494087528326888068085310017687 + 30481494578430493547390683730394 ∧
      (119908343269949249954602532813833 : ℤ) * 39494087528326888068085310017687 - 43260115977935612961709477602154 * 109469669635084269683561303765768 = -1 ∧
      0 < leadingDerivative (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ∧
      leadingDerivative k3Scale < 0 ∧
      (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) < k3Scale ∧
      k3Scale < (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_pos, leadingDerivative_k3_neg,
    new_lt_k3_lt_prev.1, new_lt_k3_lt_prev.2⟩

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
    (hs : s ^ 2 ≤ (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous (Twenty-Seven) scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the new (lower) and Twenty-Seven (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_prev_sq_le hle'
    linarith

/-- The leading derivative is negative at every scale with `s²` at least the
`k = 3` intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k3_sq_le {s : ℝ}
    (hs : k3Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k3Scale ^ 2 < s ^ 2
  · have hk3Sq : leadingDerivativeSq (k3Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k3_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk3Sq
  · have heq : s ^ 2 = k3Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k3_neg

/-- Every critical point of the leading polynomial has its square between the
new `k = 2` intermediate fraction and the `k = 3` intermediate fraction. -/
theorem critical_sq_bracket_k3 {s : ℝ} (hroot : leadingDerivative s = 0) :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < k3Scale ^ 2 := by
  constructor
  · exact (critical_sq_bracket hroot).1
  · by_contra hle
    have hle' : k3Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k3_sq_le hle'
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
`43260115977935612961709477602154 / 39494087528326888068085310017687` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale43260115977935612961709477602154.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale43260115977935612961709477602154.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale43260115977935612961709477602154.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `2`, and the new
scale strictly improves the Twenty-Seven walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (119908343269949249954602532813833 / 109469669635084269683561303765768 : ℝ) < (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale43260115977935612961709477602154.walkConstant < walkConstant :=
  ⟨scale_lt_prev_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`43260115977935612961709477602154 / 39494087528326888068085310017687` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale43260115977935612961709477602154.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale43260115977935612961709477602154.policyConstant_eq,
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
    (3024233518728979675204911058122703299087443154544695663863401760757991396158454950535516410415069567280848900876401947400573486243004409075554871596085883367243756872835278050173860251579947144781138605532194301257180473834707271 / 4822770740600843784355021726976291733224553452607790937741529838104146585933124309665612728126302841102320913092847985633414045001140619902015298648206243086890440381887560791301899779046890480995091679806772194324382513050419200 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (3024233518728979675204911058122703299087443154544695663863401760757991396158454950535516410415069567280848900876401947400573486243004409075554871596085883367243756872835278050173860251579947144781138605532194301257180473834707271 / 19291082962403375137420086907905166932898213810431163750966119352416586343732497238662450912505211364409283652371391942533656180004562479608061194592824972347561761527550243165207599116187561923980366719227088777297530052201676800 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (3024233518728979675204911058122703299087443154544695663863401760757991396158454950535516410415069567280848900876401947400573486243004409075554871596085883367243756872835278050173860251579947144781138605532194301257180473834707271 / 19291082962403375137420086907905166932898213810431163750966119352416586343732497238662450912505211364409283652371391942533656180004562479608061194592824972347561761527550243165207599116187561923980366719227088777297530052201676800 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale119908343269949249954602532813833
