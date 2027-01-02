import Trial.Rules.RoughCapFourLedgerWalkThirtyEight316767121624570567070280969702980554

/-!
# Scale Thirty-Nine for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (1007089205076601796945747386344239061 / 919416610774109406169131704150229470) / sqrt n`.

This convergent has partial quotient `3` from the Thirty-Eight and Thirty-Seven
convergents.  The exact integer certificates are
`p = 3 * p(Thirty-Eight) + p(Thirty-Seven)`,
`q = 3 * q(Thirty-Eight) + q(Thirty-Seven)` and determinant `1`.
The derivative of the leading polynomial is negative at the new (upper) scale,
which is the `k = 3` intermediate fraction between the Thirty-Eight and
Thirty-Seven scales, while it is positive at the `k = 4` intermediate fraction
`1323856326701172364016028356047219615 / 1208607431111201824311177754137029591` and
at the Thirty-Eight scale.  Thus the unique positive critical point lies strictly between the `k = 4` and `k = 3` intermediate fractions, confirming that the next
partial quotient is exactly `3` (not assumed from an approximate expansion).
All determinant, derivative-sign, and strict-improvement certificates in this
file are exact rational calculations.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-Eight walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale1007089205076601796945747386344239061

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 1007089205076601796945747386344239061 / 919416610774109406169131704150229470

/-- The `k = 4` intermediate fraction between the Thirty-Eight and
Thirty-Seven convergents, used to certify that the next partial quotient is exactly `3`. -/
noncomputable def k4Scale : ℝ := 1323856326701172364016028356047219615 / 1208607431111201824311177754137029591

/-- The leading coefficient at scale
`a = (1007089205076601796945747386344239061 / 919416610774109406169131704150229470) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (71323899195794176046389122264243512390640170682684292264308101726499861613113008506238672038779821770743423043322419002509715476435064735120213696466528343255519296301531545270741144095731768742687707496666772094226915806183860022893903972400373188713839 / 113740824581432158918946359630391689612526929236673573320468162852854818775638389101186000027823891003366546006205089408953759354962008954981164989059071361724884023390329884965044135727707288459042376774230967461100613921516361793480336258312525824000000 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (71323899195794176046389122264243512390640170682684292264308101726499861613113008506238672038779821770743423043322419002509715476435064735120213696466528343255519296301531545270741144095731768742687707496666772094226915806183860022893903972400373188713839 / 454963298325728635675785438521566758450107716946694293281872651411419275102553556404744000111295564013466184024820357635815037419848035819924659956236285446899536093561319539860176542910829153836169507096923869844402455686065447173921345033250103296000000 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (7518171343664577439312203047855485875440227682918830352049019854821717561935187165335729161263355168765409939031461468791080762184829999947652058523650588474909535527740616936286822172552220837191791208899644691793589926031966527231810553256000121988121 / 28435206145358039729736589907597922403131732309168393330117040713213704693909597275296500006955972750841636501551272352238439838740502238745291247264767840431221005847582471241261033931926822114760594193557741865275153480379090448370084064578131456000000 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-78789725034378448288346312391557599151264604178884231971323435229616691181699840889254930784277910243675155284053882752602220586165428183407517781254607024141627987665768627863989888389874393582670276173129184556815320577650443425536334015643429881948327 / 142176030726790198648682949537989612015658661545841966650585203566068523469547986376482500034779863754208182507756361761192199193702511193726456236323839202156105029237912356206305169659634110573802970967788709326375767401895452241850420322890657280000000 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17861770588334154778008006589569728787389670485203592507343759548381935379756791007663263920107387532619953453796987473330615932778459336318896589201555207468522401480249452464814609704508542601790927218255243831252024016035250420985073053565302022413357 / 35544007681697549662170737384497403003914665386460491662646300891517130867386996594120625008694965938552045626939090440298049798425627798431614059080959800539026257309478089051576292414908527643450742741947177331593941850473863060462605080722664320000000 : ℝ)

lemma scale_eq : scale = (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) := rfl

lemma k4Scale_eq : k4Scale = (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (71323899195794176046389122264243512390640170682684292264308101726499861613113008506238672038779821770743423043322419002509715476435064735120213696466528343255519296301531545270741144095731768742687707496666772094226915806183860022893903972400373188713839 / 113740824581432158918946359630391689612526929236673573320468162852854818775638389101186000027823891003366546006205089408953759354962008954981164989059071361724884023390329884965044135727707288459042376774230967461100613921516361793480336258312525824000000 : ℝ) := rfl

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
    leadingDerivative (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Thirty-Eight)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is positive at the `k = 4` intermediate fraction,
so the critical point lies above that fraction. -/
lemma leadingDerivative_k4_pos :
    0 < leadingDerivative k4Scale := by
  rw [leadingDerivative, k4Scale_eq]
  norm_num

/-- The derivative is negative at the new scale and positive at the previous
(Thirty-Eight) scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) < 0 ∧
      0 < leadingDerivative (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) :=
  ⟨leadingDerivative_new_neg, leadingDerivative_prev_pos⟩

/-- The new scale is strictly greater than the previous (Thirty-Eight) scale. -/
lemma new_scale_gt_prev :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) <
      (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) := by
  norm_num

/-- The `k = 4` intermediate fraction lies strictly between the previous
(Thirty-Eight) scale and the new scale. -/
lemma prev_lt_k4_lt_new :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) < k4Scale ∧
      k4Scale < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) := by
  constructor
  · rw [k4Scale_eq]; norm_num
  · rw [k4Scale_eq]; norm_num

lemma k4_derivative_bracket :
    0 < leadingDerivative k4Scale ∧
      leadingDerivative (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) < 0 :=
  ⟨leadingDerivative_k4_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 3)
from the Thirty-Eight and Thirty-Seven convergents. -/
lemma scale_recurrence_num :
    (1007089205076601796945747386344239061 : ℤ) = 3 * 316767121624570567070280969702980554 + 56787840202890095734904477235297399 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 3)
from the Thirty-Eight and Thirty-Seven convergents. -/
lemma scale_recurrence_den :
    (919416610774109406169131704150229470 : ℤ) = 3 * 289190820337092418142046049986800121 + 51844149762832151742993554189829107 := by
  norm_num

/-- The new and Thirty-Eight continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (1007089205076601796945747386344239061 : ℤ) * 289190820337092418142046049986800121 - 316767121624570567070280969702980554 * 919416610774109406169131704150229470 = 1 := by
  norm_num

/-- The new and Thirty-Seven continued-fraction scales have determinant `-3`. -/
lemma scale_determinant_thirtySeven :
    (1007089205076601796945747386344239061 : ℤ) * 51844149762832151742993554189829107 - 56787840202890095734904477235297399 * 919416610774109406169131704150229470 = -3 := by
  norm_num

/-- The `k = 4` intermediate fraction is the sum of the new and Thirty-Eight
convergents. -/
lemma k4_num_eq :
    (1323856326701172364016028356047219615 : ℤ) = 1007089205076601796945747386344239061 + 316767121624570567070280969702980554 := by
  norm_num

lemma k4_den_eq :
    (1208607431111201824311177754137029591 : ℤ) = 919416610774109406169131704150229470 + 289190820337092418142046049986800121 := by
  norm_num

/-- Combined exact certificate for the partial quotient `3`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_three_certificate :
    (1007089205076601796945747386344239061 : ℤ) = 3 * 316767121624570567070280969702980554 + 56787840202890095734904477235297399 ∧
      (919416610774109406169131704150229470 : ℤ) = 3 * 289190820337092418142046049986800121 + 51844149762832151742993554189829107 ∧
      (1007089205076601796945747386344239061 : ℤ) * 289190820337092418142046049986800121 - 316767121624570567070280969702980554 * 919416610774109406169131704150229470 = 1 ∧
      leadingDerivative (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) < 0 ∧
      0 < leadingDerivative k4Scale ∧
      (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) < k4Scale ∧
      k4Scale < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_neg, leadingDerivative_k4_pos,
    prev_lt_k4_lt_new.1, prev_lt_k4_lt_new.2⟩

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
`k = 4` intermediate fraction squared. -/
lemma leadingDerivative_pos_of_k4_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ k4Scale ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < k4Scale ^ 2
  · have hk4Sq : 0 < leadingDerivativeSq (k4Scale ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k4_pos
    exact hk4Sq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = k4Scale ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k4_pos

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Thirty-Eight) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- The leading derivative is negative at every scale with `s²` at least the
new (Thirty-Nine) scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the previous (lower) and new (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
    linarith

/-- Every critical point of the leading polynomial has its square between the
`k = 4` intermediate fraction and the new (Thirty-Nine) scale. -/
theorem critical_sq_bracket_k4 {s : ℝ} (hroot : leadingDerivative s = 0) :
    k4Scale ^ 2 < s ^ 2 ∧
      s ^ 2 < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k4Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k4_sq_le hle'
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
`316767121624570567070280969702980554 / 289190820337092418142046049986800121` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale316767121624570567070280969702980554.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale316767121624570567070280969702980554.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale316767121624570567070280969702980554.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `3`, and the new
scale strictly improves the Thirty-Eight walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (316767121624570567070280969702980554 / 289190820337092418142046049986800121 : ℝ) < (1007089205076601796945747386344239061 / 919416610774109406169131704150229470 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale316767121624570567070280969702980554.walkConstant < walkConstant :=
  ⟨new_scale_gt_prev, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`316767121624570567070280969702980554 / 289190820337092418142046049986800121` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale316767121624570567070280969702980554.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale316767121624570567070280969702980554.policyConstant_eq,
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
    (71323899195794176046389122264243512390640170682684292264308101726499861613113008506238672038779821770743423043322419002509715476435064735120213696466528343255519296301531545270741144095731768742687707496666772094226915806183860022893903972400373188713839 / 113740824581432158918946359630391689612526929236673573320468162852854818775638389101186000027823891003366546006205089408953759354962008954981164989059071361724884023390329884965044135727707288459042376774230967461100613921516361793480336258312525824000000 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (71323899195794176046389122264243512390640170682684292264308101726499861613113008506238672038779821770743423043322419002509715476435064735120213696466528343255519296301531545270741144095731768742687707496666772094226915806183860022893903972400373188713839 / 454963298325728635675785438521566758450107716946694293281872651411419275102553556404744000111295564013466184024820357635815037419848035819924659956236285446899536093561319539860176542910829153836169507096923869844402455686065447173921345033250103296000000 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (71323899195794176046389122264243512390640170682684292264308101726499861613113008506238672038779821770743423043322419002509715476435064735120213696466528343255519296301531545270741144095731768742687707496666772094226915806183860022893903972400373188713839 / 454963298325728635675785438521566758450107716946694293281872651411419275102553556404744000111295564013466184024820357635815037419848035819924659956236285446899536093561319539860176542910829153836169507096923869844402455686065447173921345033250103296000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale1007089205076601796945747386344239061
