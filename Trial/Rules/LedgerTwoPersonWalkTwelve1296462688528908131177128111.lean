import Trial.Rules.LedgerTwoPersonWalkEleven916073792655818002751361818

/-!
# A seventh consecutive continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (1296462688528908131177128111 / 1183598558175065322527465419) / sqrt n`.  This is the next
continued-fraction convergent after
`916073792655818002751361818 / 836324585167738401537897331` (partial quotient `1`), and hence the next convergent after
`380388895873090128425766293 / 347273973007326920989568088` to the maximizer of the leading
polynomial.  Its finite-horizon correction is a nonnegative quadratic for every
`n ≥ 2`, and its leading coefficient strictly improves the
`916073792655818002751361818 / 836324585167738401537897331` constant.

The derivative of the leading polynomial is strictly decreasing as a function of
`s ^ 2`, so the two consecutive continued-fraction scales bracket the unique
maximizer, with the derivative positive at the new (lower) scale and negative at
the previous (upper) scale.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale1296462688528908131177128111

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 1296462688528908131177128111 / 1183598558175065322527465419

/-- The exact leading coefficient at scale
`a = (1296462688528908131177128111 / 1183598558175065322527465419) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  52238375461639434200231864621702759666620921127365619541553189462965202957340633710719434173695156298316640113316708450376597523237323359194215025264332809113884650825681810561341586647215097133 / 83304978650854342727416207453228975875597082564921843572433032285239990015435944470886868740325625763410218093018223435222826335495314350180048083087724250265876487014200817196695789302618598400

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  52238375461639434200231864621702759666620921127365619541553189462965202957340633710719434173695156298316640113316708450376597523237323359194215025264332809113884650825681810561341586647215097133 / 333219914603417370909664829812915903502388330259687374289732129140959960061743777883547474961302503053640872372072893740891305341981257400720192332350897001063505948056803268786783157210474393600

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (52238375461639434200231864621702759666620921127365619541553189462965202957340633710719434173695156298316640113316708450376597523237323359194215025264332809113884650825681810561341586647215097133 / 83304978650854342727416207453228975875597082564921843572433032285239990015435944470886868740325625763410218093018223435222826335495314350180048083087724250265876487014200817196695789302618598400 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  norm_num

lemma correctionA_eq : correctionA =
    (5506387926957971670204433634981940997472873752400132632007608813567354543631296712172282110069833140525561581933143726482201113735142610096218417447153406322049288375539031071919166592375535793 / 20826244662713585681854051863307243968899270641230460893108258071309997503858986117721717185081406440852554523254555858805706583873828587545012020771931062566469121753550204299173947325654649600 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-2308256999560055697999777976818780649359556468265038748566441727245111930134652961844234729673604111252104550972081921999621783862591862391598385941182845023489549075444895265808039114017647233 / 4165248932542717136370810372661448793779854128246092178621651614261999500771797223544343437016281288170510904650911171761141316774765717509002404154386212513293824350710040859834789465130929920 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (104657192208929495717002810349596073211835484630226512300841684221328784365326564572379848412111769556380540390218161200999569560573941397939734329518737895807923895586894315028698526407279807 / 208262446627135856818540518633072439688992706412304608931082580713099975038589861177217171850814064408525545232545558588057065838738285875450120207719310625664691217535502042991739473256546496 : ℝ) := by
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

/-- The leading polynomial is increasing at the new continued-fraction scale. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (916073792655818002751361818 / 836324585167738401537897331 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) ∧
      leadingDerivative (916073792655818002751361818 / 836324585167738401537897331 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (1296462688528908131177128111 : ℤ) = 1 * 916073792655818002751361818 + 380388895873090128425766293 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (1183598558175065322527465419 : ℤ) = 1 * 836324585167738401537897331 + 347273973007326920989568088 := by
  norm_num

/-- The two consecutive continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (1296462688528908131177128111 : ℤ) * 836324585167738401537897331 -
      916073792655818002751361818 * 1183598558175065322527465419 = -1 := by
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
    (hs : s ^ 2 ≤ (1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (916073792655818002751361818 / 836324585167738401537897331 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (916073792655818002751361818 / 836324585167738401537897331 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((916073792655818002751361818 / 836324585167738401537897331 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (916073792655818002751361818 / 836324585167738401537897331 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every positive critical point of the leading polynomial has its square in
the bracket between the two consecutive continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (916073792655818002751361818 / 836324585167738401537897331 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (1296462688528908131177128111 / 1183598558175065322527465419 : ℝ) ^ 2 :=
      le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_sq_le_new hle'
    linarith
  · by_contra hle
    have hle' : (916073792655818002751361818 / 836324585167738401537897331 : ℝ) ^ 2 ≤ s ^ 2 :=
      le_of_not_gt hle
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
    rw [correctionA, scale_eq]
    norm_num
  have hlin : 0 ≤ 4 * correctionA + correctionB := by
    rw [correctionA, correctionB, scale_eq]
    norm_num
  have hconst : 0 ≤ 4 * correctionA + 2 * correctionB + correctionC := by
    rw [correctionA, correctionB, correctionC, scale_eq]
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

/-- The new convergent strictly improves the previous
`916073792655818002751361818/836324585167738401537897331` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale916073792655818002751361818.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale916073792655818002751361818.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale916073792655818002751361818.scale_eq,
      scale_eq]
  norm_num

/-- The induced policy constant strictly improves the previous
`916073792655818002751361818/836324585167738401537897331` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale916073792655818002751361818.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale916073792655818002751361818.policyConstant_eq,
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
    (52238375461639434200231864621702759666620921127365619541553189462965202957340633710719434173695156298316640113316708450376597523237323359194215025264332809113884650825681810561341586647215097133 / 83304978650854342727416207453228975875597082564921843572433032285239990015435944470886868740325625763410218093018223435222826335495314350180048083087724250265876487014200817196695789302618598400 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (52238375461639434200231864621702759666620921127365619541553189462965202957340633710719434173695156298316640113316708450376597523237323359194215025264332809113884650825681810561341586647215097133 / 333219914603417370909664829812915903502388330259687374289732129140959960061743777883547474961302503053640872372072893740891305341981257400720192332350897001063505948056803268786783157210474393600 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (52238375461639434200231864621702759666620921127365619541553189462965202957340633710719434173695156298316640113316708450376597523237323359194215025264332809113884650825681810561341586647215097133 / 333219914603417370909664829812915903502388330259687374289732129140959960061743777883547474961302503053640872372072893740891305341981257400720192332350897001063505948056803268786783157210474393600 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale1296462688528908131177128111
