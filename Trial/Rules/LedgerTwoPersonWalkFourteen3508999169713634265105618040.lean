import Trial.Rules.LedgerTwoPersonWalkThirteen2212536481184726133928489929

/-!
# A further consecutive continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (3508999169713634265105618040 / 3203521701517869046592828169) / sqrt n`.  This is the next
continued-fraction convergent after
`2212536481184726133928489929 / 2019923143342803724065362750` (partial quotient `1`), and hence the next convergent after
`1296462688528908131177128111 / 1183598558175065322527465419` to the maximizer of the leading
polynomial.  Its finite-horizon correction is a nonnegative quadratic for every
`n ≥ 2`, and its leading coefficient strictly improves the
`2212536481184726133928489929 / 2019923143342803724065362750` constant.

The derivative of the leading polynomial is strictly decreasing as a function of
`s ^ 2`, so the two consecutive continued-fraction scales bracket the unique
maximizer, with the derivative positive at the new (lower) scale and negative at
the previous (upper) scale.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale3508999169713634265105618040

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 3508999169713634265105618040 / 3203521701517869046592828169

/-- The leading coefficient at scale
`a = (3508999169713634265105618040 / 3203521701517869046592828169) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  3618771383085728461835131964082021279769113647185023277502692710724951896673189539914697244328515505226476013811579695091841577415038496952549341458454547362199999579945785942306591523943296384 / 5770885295459727241050813966875434775195445677937030318348197195421826183208426582275390191622457772774776954193417829844530384720450372594334624195018575497928426638040728121195804364475958815

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  904692845771432115458782991020505319942278411796255819375673177681237974168297384978674311082128876306619003452894923772960394353759624238137335364613636840549999894986446485576647880985824096 / 5770885295459727241050813966875434775195445677937030318348197195421826183208426582275390191622457772774776954193417829844530384720450372594334624195018575497928426638040728121195804364475958815

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (3618771383085728461835131964082021279769113647185023277502692710724951896673189539914697244328515505226476013811579695091841577415038496952549341458454547362199999579945785942306591523943296384 / 5770885295459727241050813966875434775195445677937030318348197195421826183208426582275390191622457772774776954193417829844530384720450372594334624195018575497928426638040728121195804364475958815 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  norm_num

lemma correctionA_eq : correctionA =
    (305160470679290808877969084672762323719325394548102870850336339699204857526663135371469458415348735633134120754572451938176805061032940805340350477770506945688200150687310832967470781893413760 / 1154177059091945448210162793375086955039089135587406063669639439084365236641685316455078038324491554554955390838683565968906076944090074518866924839003715099585685327608145624239160872895191763 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-639610577549388945563814932908937584730757429268544058561020423505220278547291282879191218981649721120934373953782109475231257615041336639785652210374887084100489316343329063100597159937280000 / 1154177059091945448210162793375086955039089135587406063669639439084365236641685316455078038324491554554955390838683565968906076944090074518866924839003715099585685327608145624239160872895191763 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (1740010245814290098520342993883467109061311424651243133547367085753713808295218850288312796396050888034833912501940017502812128431979378353018687993172937300038179059798141869616975531520000000 / 3462531177275836344630488380125260865117267406762218191008918317253095709925055949365234114973474663664866172516050697906718230832270223556600774517011145298757055982824436872717482618685575289 : ℝ) := by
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
    0 < leadingDerivative (3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (2212536481184726133928489929 / 2019923143342803724065362750 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) ∧
      leadingDerivative (2212536481184726133928489929 / 2019923143342803724065362750 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (3508999169713634265105618040 : ℤ) = 1 * 2212536481184726133928489929 + 1296462688528908131177128111 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (3203521701517869046592828169 : ℤ) = 1 * 2019923143342803724065362750 + 1183598558175065322527465419 := by
  norm_num

/-- The two consecutive continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (3508999169713634265105618040 : ℤ) * 2019923143342803724065362750 -
      2212536481184726133928489929 * 3203521701517869046592828169 = -1 := by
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
    (hs : s ^ 2 ≤ (3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (2212536481184726133928489929 / 2019923143342803724065362750 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (2212536481184726133928489929 / 2019923143342803724065362750 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((2212536481184726133928489929 / 2019923143342803724065362750 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (2212536481184726133928489929 / 2019923143342803724065362750 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every positive critical point of the leading polynomial has its square in
the bracket between the two consecutive continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (2212536481184726133928489929 / 2019923143342803724065362750 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (3508999169713634265105618040 / 3203521701517869046592828169 : ℝ) ^ 2 :=
      le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_sq_le_new hle'
    linarith
  · by_contra hle
    have hle' : (2212536481184726133928489929 / 2019923143342803724065362750 : ℝ) ^ 2 ≤ s ^ 2 :=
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
`2212536481184726133928489929/2019923143342803724065362750` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2212536481184726133928489929.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale2212536481184726133928489929.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale2212536481184726133928489929.scale_eq,
      scale_eq]
  norm_num

/-- The induced policy constant strictly improves the previous
`2212536481184726133928489929/2019923143342803724065362750` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2212536481184726133928489929.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale2212536481184726133928489929.policyConstant_eq,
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
    (3618771383085728461835131964082021279769113647185023277502692710724951896673189539914697244328515505226476013811579695091841577415038496952549341458454547362199999579945785942306591523943296384 / 5770885295459727241050813966875434775195445677937030318348197195421826183208426582275390191622457772774776954193417829844530384720450372594334624195018575497928426638040728121195804364475958815 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (904692845771432115458782991020505319942278411796255819375673177681237974168297384978674311082128876306619003452894923772960394353759624238137335364613636840549999894986446485576647880985824096 / 5770885295459727241050813966875434775195445677937030318348197195421826183208426582275390191622457772774776954193417829844530384720450372594334624195018575497928426638040728121195804364475958815 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (904692845771432115458782991020505319942278411796255819375673177681237974168297384978674311082128876306619003452894923772960394353759624238137335364613636840549999894986446485576647880985824096 / 5770885295459727241050813966875434775195445677937030318348197195421826183208426582275390191622457772774776954193417829844530384720450372594334624195018575497928426638040728121195804364475958815 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale3508999169713634265105618040
