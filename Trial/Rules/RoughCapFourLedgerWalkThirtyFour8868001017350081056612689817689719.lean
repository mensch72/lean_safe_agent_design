import Trial.Rules.RoughCapFourLedgerWalkThirtyThree6223917558069845225920514073424402

/-!
# Scale Thirty-Four for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (8868001017350081056612689817689719 / 8095993283031167111163003885480065) / sqrt n`.

This convergent has partial quotient `1` from the Thirty-Three and Thirty-Two
convergents: `p = p(Thirty-Three) + p(Thirty-Two)` and similarly for `q`.
Its determinant with Thirty-Three is `-1` (and with Thirty-Two is `+1`).  The
derivative of the leading polynomial is positive at the new (lower) scale and
negative at Thirty-Three and at the `k = 2` intermediate fraction
`15091918575419926282533203891114121 / 13778084956869325204752271266694456`, which is the mediant of the new and Thirty-Three scales.
The unique positive critical point lies strictly between the new scale and
that `k = 2` intermediate fraction, confirming that the partial quotient is
exactly `1` (not assumed from an approximate expansion).

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-Three walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale8868001017350081056612689817689719

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 8868001017350081056612689817689719 / 8095993283031167111163003885480065

/-- The `k = 2` intermediate fraction between the new and Thirty-Three
convergents, used to certify that the partial quotient is exactly `1`. -/
noncomputable def k2Scale : ℝ := 15091918575419926282533203891114121 / 13778084956869325204752271266694456

/-- The leading coefficient at scale
`a = (8868001017350081056612689817689719 / 8095993283031167111163003885480065) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (292778803527952721500249706109985258947550390288811608407789745364167321937211365855434499935641839728083067101879035409350424934120920237911849617729671205034969410331547245098165855354996964323408636297243852884451721437413279065347562841 / 466896831338662248495714060181173157463254960830431147844263803485086900025000198084161263679645126572242605744246062297165627327963388961999938518103627399215440151189793196172337849705035788480541157274391523265835604642110038344272000000 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (292778803527952721500249706109985258947550390288811608407789745364167321937211365855434499935641839728083067101879035409350424934120920237911849617729671205034969410331547245098165855354996964323408636297243852884451721437413279065347562841 / 1867587325354648993982856240724692629853019843321724591377055213940347600100000792336645054718580506288970422976984249188662509311853555847999754072414509596861760604759172784689351398820143153922164629097566093063342418568440153377088000000 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (30861481712795275735670003253860410244659660403224875231935290344828744061727375689228455452818326705674342744395432640121699156086033439462206163138537480281355922681358602352656330198847109698223056180902029827397748576005213157864605469 / 116724207834665562123928515045293289365813740207607786961065950871271725006250049521040315919911281643060651436061515574291406831990847240499984629525906849803860037797448299043084462426258947120135289318597880816458901160527509586068000000 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-323425411201046283216267257041411179185155486187249025336053110314244026026595062736464764993090227786002335776015563598702916426181434922732697093865711752581870397903107223069125092755150814640216655893820614766418929183581323098760601973 / 583621039173327810619642575226466446829068701038038934805329754356358625031250247605201579599556408215303257180307577871457034159954236202499923147629534249019300188987241495215422312131294735600676446592989404082294505802637547930340000000 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (73321115091975028967644226398287944776923288999225110494042124379459435187556285423635535461401166672814083106400050123959222136932694933135060107374315955345755627426203340239681284806567685216219713373567767287620668136399880655303647863 / 145905259793331952654910643806616611707267175259509733701332438589089656257812561901300394899889102053825814295076894467864258539988559050624980786907383562254825047246810373803855578032823683900169111648247351020573626450659386982585000000 : ℝ)

lemma scale_eq : scale = (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) := rfl

lemma k2Scale_eq : k2Scale = (15091918575419926282533203891114121 / 13778084956869325204752271266694456 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (292778803527952721500249706109985258947550390288811608407789745364167321937211365855434499935641839728083067101879035409350424934120920237911849617729671205034969410331547245098165855354996964323408636297243852884451721437413279065347562841 / 466896831338662248495714060181173157463254960830431147844263803485086900025000198084161263679645126572242605744246062297165627327963388961999938518103627399215440151189793196172337849705035788480541157274391523265835604642110038344272000000 : ℝ) := rfl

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
    0 < leadingDerivative (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous (Thirty-Three)
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is also decreasing at the `k = 2` intermediate
fraction, so the critical point lies below that fraction. -/
lemma leadingDerivative_k2_neg :
    leadingDerivative k2Scale < 0 := by
  rw [leadingDerivative, k2Scale_eq]
  norm_num

/-- The derivative is positive at the new scale and negative at the previous
(Thirty-Three) scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ∧
      leadingDerivative (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the previous (Thirty-Three) scale. -/
lemma new_scale_lt_prev :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) := by
  norm_num

/-- The new scale is the `k = 1` intermediate fraction and `k2Scale` is the
`k = 2` intermediate fraction; the critical point is bracketed above the new
scale and `k2Scale` lies strictly between the new scale and the previous scale. -/
lemma new_lt_k2_lt_prev :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) < k2Scale ∧
      k2Scale < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) := by
  constructor
  · rw [k2Scale_eq]; norm_num
  · rw [k2Scale_eq]; norm_num

lemma k2_derivative_bracket :
    0 < leadingDerivative (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ∧
      leadingDerivative k2Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k2_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Thirty-Three and Thirty-Two convergents. -/
lemma scale_recurrence_num :
    (8868001017350081056612689817689719 : ℤ) = 1 * 6223917558069845225920514073424402 + 2644083459280235830692175744265317 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Thirty-Three and Thirty-Two convergents. -/
lemma scale_recurrence_den :
    (8095993283031167111163003885480065 : ℤ) = 1 * 5682091673838158093589267381214391 + 2413901609193009017573736504265674 := by
  norm_num

/-- The new and Thirty-Three continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (8868001017350081056612689817689719 : ℤ) * 5682091673838158093589267381214391 - 6223917558069845225920514073424402 * 8095993283031167111163003885480065 = -1 := by
  norm_num

/-- The new and Thirty-Two continued-fraction scales have determinant `+1`. -/
lemma scale_determinant_thirtyTwo :
    (8868001017350081056612689817689719 : ℤ) * 2413901609193009017573736504265674 - 2644083459280235830692175744265317 * 8095993283031167111163003885480065 = 1 := by
  norm_num

/-- The `k = 2` intermediate fraction is the sum of the new and Thirty-Three
convergents. -/
lemma k2_num_eq :
    (15091918575419926282533203891114121 : ℤ) = 8868001017350081056612689817689719 + 6223917558069845225920514073424402 := by
  norm_num

lemma k2_den_eq :
    (13778084956869325204752271266694456 : ℤ) = 8095993283031167111163003885480065 + 5682091673838158093589267381214391 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (8868001017350081056612689817689719 : ℤ) = 1 * 6223917558069845225920514073424402 + 2644083459280235830692175744265317 ∧
      (8095993283031167111163003885480065 : ℤ) = 1 * 5682091673838158093589267381214391 + 2413901609193009017573736504265674 ∧
      (8868001017350081056612689817689719 : ℤ) * 5682091673838158093589267381214391 - 6223917558069845225920514073424402 * 8095993283031167111163003885480065 = -1 ∧
      0 < leadingDerivative (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ∧
      leadingDerivative k2Scale < 0 ∧
      (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) < k2Scale ∧
      k2Scale < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_pos, leadingDerivative_k2_neg,
    new_lt_k2_lt_prev.1, new_lt_k2_lt_prev.2⟩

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
    (hs : s ^ 2 ≤ (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
`k = 2` intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k2_sq_le {s : ℝ}
    (hs : k2Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k2Scale ^ 2 < s ^ 2
  · have hk2Sq : leadingDerivativeSq (k2Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k2_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk2Sq
  · have heq : s ^ 2 = k2Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k2_neg

/-- The leading derivative is negative at every scale with `s²` at least the
previous (Thirty-Three) scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the new scale and the `k = 2` intermediate fraction. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < k2Scale ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : k2Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k2_sq_le hle'
    linarith

/-- Every critical point of the leading polynomial also has its square strictly
between the new scale and the previous (Thirty-Three) scale. -/
theorem critical_sq_bracket_prev {s : ℝ} (hroot : leadingDerivative s = 0) :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 := by
  constructor
  · exact (critical_sq_bracket hroot).1
  · by_contra hle
    have hle' : (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_prev_sq_le hle'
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
`6223917558069845225920514073424402 / 5682091673838158093589267381214391` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale6223917558069845225920514073424402.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale6223917558069845225920514073424402.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale6223917558069845225920514073424402.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Thirty-Three walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale6223917558069845225920514073424402.walkConstant < walkConstant :=
  ⟨new_scale_lt_prev, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`6223917558069845225920514073424402 / 5682091673838158093589267381214391` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale6223917558069845225920514073424402.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale6223917558069845225920514073424402.policyConstant_eq,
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
    (292778803527952721500249706109985258947550390288811608407789745364167321937211365855434499935641839728083067101879035409350424934120920237911849617729671205034969410331547245098165855354996964323408636297243852884451721437413279065347562841 / 466896831338662248495714060181173157463254960830431147844263803485086900025000198084161263679645126572242605744246062297165627327963388961999938518103627399215440151189793196172337849705035788480541157274391523265835604642110038344272000000 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (292778803527952721500249706109985258947550390288811608407789745364167321937211365855434499935641839728083067101879035409350424934120920237911849617729671205034969410331547245098165855354996964323408636297243852884451721437413279065347562841 / 1867587325354648993982856240724692629853019843321724591377055213940347600100000792336645054718580506288970422976984249188662509311853555847999754072414509596861760604759172784689351398820143153922164629097566093063342418568440153377088000000 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < (292778803527952721500249706109985258947550390288811608407789745364167321937211365855434499935641839728083067101879035409350424934120920237911849617729671205034969410331547245098165855354996964323408636297243852884451721437413279065347562841 / 1867587325354648993982856240724692629853019843321724591377055213940347600100000792336645054718580506288970422976984249188662509311853555847999754072414509596861760604759172784689351398820143153922164629097566093063342418568440153377088000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale8868001017350081056612689817689719
