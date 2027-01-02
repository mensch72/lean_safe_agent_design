import Trial.Rules.RoughCapFourLedgerWalkTwentyFour3772097322505257239605877631638

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (9872004663857588930525899992629 / 9012592949896394520694626287293) / sqrt n`.
This convergent has partial quotient `2` from the Twenty-Four and Twenty-Three
convergents.  The new (upper) scale and the Twenty-Four (lower) scale bracket
the unique positive critical point of the leading polynomial: the derivative
is negative at the new scale and positive at the Twenty-Four scale.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Twenty-Four walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 9872004663857588930525899992629 / 9012592949896394520694626287293

/-- The leading coefficient at scale
`a = (9872004663857588930525899992629 / 9012592949896394520694626287293) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (77536638331096600200780271068153565997461191689674362695934534910449867446709960078605494133410006465699396644738300443338312698238390453115482004722855036210609220416236084957104230347718099771216568050366144947040471959 / 123648332164813141172813855834094119171882165670663578774397052582715201924333076752133806919926451199550282402299004231959165714070465942506174921438820888916223154730687426942365907442944637340724264409224031601929139200 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (77536638331096600200780271068153565997461191689674362695934534910449867446709960078605494133410006465699396644738300443338312698238390453115482004722855036210609220416236084957104230347718099771216568050366144947040471959 / 494593328659252564691255423336376476687528662682654315097588210330860807697332307008535227679705804798201129609196016927836662856281863770024699685755283555664892618922749707769463629771778549362897057636896126407716556800 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (8173049131605935977220629803320727299533095107489980726529867216895324033322264787498379590820822236547504167359261897675484318628700624069406206600753785787740616945913455257422059375797581254554027355449752150900550227 / 30912083041203285293203463958523529792970541417665894693599263145678800481083269188033451729981612799887570600574751057989791428517616485626543730359705222229055788682671856735591476860736159335181066102306007900482284800 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-3426111294014834182410961676733628161603716180519451693991973980546695665865858205029541070405410812798956430690413748436914766080394457589505154890038911275907466939864284013678975167608687815221701691877821239152397683 / 6182416608240657058640692791704705958594108283533178938719852629135760096216653837606690345996322559977514120114950211597958285703523297125308746071941044445811157736534371347118295372147231867036213220461201580096456960 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (155341102960041316854793159551227107375615485449960512384226675845513485291199203561063043911007513842802142475800830811486146595176114654385399003557482201820104855845192564846800806563901820835992668622836442620104653 / 309120830412032852932034639585235297929705414176658946935992631456788004810832691880334517299816127998875706005747510579897914285176164856265437303597052222290557886826718567355914768607361593351810661023060079004822848 : ℝ)

lemma scale_eq : scale = (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (77536638331096600200780271068153565997461191689674362695934534910449867446709960078605494133410006465699396644738300443338312698238390453115482004722855036210609220416236084957104230347718099771216568050366144947040471959 / 123648332164813141172813855834094119171882165670663578774397052582715201924333076752133806919926451199550282402299004231959165714070465942506174921438820888916223154730687426942365907442944637340724264409224031601929139200 : ℝ) := rfl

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

/-- The leading polynomial is decreasing at the new continued-fraction scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (3772097322505257239605877631638 / 3443715728741309985306804868515 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (3772097322505257239605877631638 / 3443715728741309985306804868515 : ℝ) ∧
      leadingDerivative (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 2)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (9872004663857588930525899992629 : ℤ) = 2 * 3772097322505257239605877631638 + 2327810018847074451314144729353 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 2)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (9012592949896394520694626287293 : ℤ) = 2 * 3443715728741309985306804868515 + 2125161492413774550081016550263 := by
  norm_num

/-- The new and Twenty-Four continued-fraction scales have determinant `1` up to sign. -/
lemma scale_determinant :
    (9872004663857588930525899992629 : ℤ) * 3443715728741309985306804868515 - 3772097322505257239605877631638 * 9012592949896394520694626287293 = 1 := by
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
Twenty-Four scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (3772097322505257239605877631638 / 3443715728741309985306804868515 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (3772097322505257239605877631638 / 3443715728741309985306804868515 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((3772097322505257239605877631638 / 3443715728741309985306804868515 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (3772097322505257239605877631638 / 3443715728741309985306804868515 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the two consecutive continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (3772097322505257239605877631638 / 3443715728741309985306804868515 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (3772097322505257239605877631638 / 3443715728741309985306804868515 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (9872004663857588930525899992629 / 9012592949896394520694626287293 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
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
`3772097322505257239605877631638 / 3443715728741309985306804868515` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale3772097322505257239605877631638.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale3772097322505257239605877631638.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale3772097322505257239605877631638.scale_eq,
      scale_eq]
  norm_num

/-- The induced policy constant strictly improves the previous
`3772097322505257239605877631638 / 3443715728741309985306804868515` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale3772097322505257239605877631638.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale3772097322505257239605877631638.policyConstant_eq,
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
    (77536638331096600200780271068153565997461191689674362695934534910449867446709960078605494133410006465699396644738300443338312698238390453115482004722855036210609220416236084957104230347718099771216568050366144947040471959 / 123648332164813141172813855834094119171882165670663578774397052582715201924333076752133806919926451199550282402299004231959165714070465942506174921438820888916223154730687426942365907442944637340724264409224031601929139200 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (77536638331096600200780271068153565997461191689674362695934534910449867446709960078605494133410006465699396644738300443338312698238390453115482004722855036210609220416236084957104230347718099771216568050366144947040471959 / 494593328659252564691255423336376476687528662682654315097588210330860807697332307008535227679705804798201129609196016927836662856281863770024699685755283555664892618922749707769463629771778549362897057636896126407716556800 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (77536638331096600200780271068153565997461191689674362695934534910449867446709960078605494133410006465699396644738300443338312698238390453115482004722855036210609220416236084957104230347718099771216568050366144947040471959 / 494593328659252564691255423336376476687528662682654315097588210330860807697332307008535227679705804798201129609196016927836662856281863770024699685755283555664892618922749707769463629771778549362897057636896126407716556800 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale9872004663857588930525899992629
