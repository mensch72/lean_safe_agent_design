import Trial.Rules.RoughCapFourLedgerWalkFortyEight67673998775872929652125607789931672548083

/-!
# Scale Forty-Nine for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085) / sqrt n`.

This is the next continued-fraction convergent after the Forty-Eight scale,
with exact partial quotient `4` from the Forty-Eight and Forty-Seven convergents:
`p = 4 * p(Forty-Eight) + p(Forty-Seven)` and
`q = 4 * q(Forty-Eight) + q(Forty-Seven)`, with determinant `1` against
Forty-Eight and determinant `-4` against Forty-Seven.  The derivative of the
leading polynomial is negative at the new scale (the `k = 4` intermediate
fraction) and positive at the `k = 5` intermediate fraction
`349556302287874557603814892872697275840559 / 319125524436340376442636567244215316688541`,
so the unique positive critical point lies strictly between the `k = 5` and
`k = 4` intermediate fractions.  This certifies that the next partial quotient
is exactly `4` without assuming decimal expansions.  Every determinant,
derivative-sign, ordering, and strict-improvement certificate in this file is
an exact rational calculation verified by Lean.

The finite-horizon correction numerator is a nonnegative quadratic in the
horizon `n` for every `n ≥ 2`, and the leading coefficient strictly improves
the Forty-Eight walk constant.  This gives an explicit rational no-lot
two-person lower bound for every horizon; it is not a claim about the global
ledger constant or any optimality property.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale281882303512001627951689285082765603292476

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085

/-- The `k = 5` intermediate fraction between the Forty-Eight and Forty-Seven
convergents, used to pin the next partial quotient at exactly `4`. -/
noncomputable def k5Scale : ℝ := 349556302287874557603814892872697275840559 / 319125524436340376442636567244215316688541

/-- The leading coefficient at scale
`a = (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (9374200066401386728290846849855239894115286347490841696475686163593563170048846856074008773826297870033227584143446693746991866164199678555509688636249169061727289860398400236536586523759005375710510286872156783224564779706153130293911122440865998395441806718693291093979837452794764975156 / 14949116037765405488112965010232512335793350749759635372375189911473413752967924485139725167175633778403907788931490571940981943834223965801697810456823892048202451697113169503155498362378937645061383497408110279158676525605234507250705578147053963027634878116423784284380687519933385515625 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (2343550016600346682072711712463809973528821586872710424118921540898390792512211714018502193456574467508306896035861673436747966541049919638877422159062292265431822465099600059134146630939751343927627571718039195806141194926538282573477780610216499598860451679673322773494959363198691243789 / 14949116037765405488112965010232512335793350749759635372375189911473413752967924485139725167175633778403907788931490571940981943834223965801697810456823892048202451697113169503155498362378937645061383497408110279158676525605234507250705578147053963027634878116423784284380687519933385515625 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (3952495200271011513026424692919538610353078071514403660122870413862985134247406746074312692716704154661168215017440645691174457188987651769261751860682512210349516262208135218989068878734118697087853360486066488234378479084515885393199849766752879862983294649483530302909338143353393289816 / 14949116037765405488112965010232512335793350749759635372375189911473413752967924485139725167175633778403907788931490571940981943834223965801697810456823892048202451697113169503155498362378937645061383497408110279158676525605234507250705578147053963027634878116423784284380687519933385515625 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-41421776093395108532807475740978409114105182213751602330428781462550582178699731878874160140799303669162356133024458549942873178676616648556628823974114876592283142502011008825201616873196381897697860593205106155835038184295668728677633760121159145049682346247045570391433172480078237603072 / 74745580188827027440564825051162561678966753748798176861875949557367068764839622425698625835878168892019538944657452859704909719171119829008489052284119460241012258485565847515777491811894688225306917487040551395793382628026172536253527890735269815138174390582118921421903437599666927578125 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (37561560805992940378962013961037878040105553078988560767035556486406483544283334304693952898637213124910691333710498817164980388613178307057536836598237299939248545980128641851467021825300052108987836150895837678363230865192244536471757360084445898557928444799230291174814841006800007798528 / 74745580188827027440564825051162561678966753748798176861875949557367068764839622425698625835878168892019538944657452859704909719171119829008489052284119460241012258485565847515777491811894688225306917487040551395793382628026172536253527890735269815138174390582118921421903437599666927578125 : ℝ)

lemma scale_eq : scale = (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) := rfl

lemma k5Scale_eq : k5Scale = (349556302287874557603814892872697275840559 / 319125524436340376442636567244215316688541 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (9374200066401386728290846849855239894115286347490841696475686163593563170048846856074008773826297870033227584143446693746991866164199678555509688636249169061727289860398400236536586523759005375710510286872156783224564779706153130293911122440865998395441806718693291093979837452794764975156 / 14949116037765405488112965010232512335793350749759635372375189911473413752967924485139725167175633778403907788931490571940981943834223965801697810456823892048202451697113169503155498362378937645061383497408110279158676525605234507250705578147053963027634878116423784284380687519933385515625 : ℝ) := rfl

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

/-- The leading polynomial is decreasing at the new (higher) continued-fraction
scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous Forty-Eight
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the `k = 5` intermediate fraction,
so the critical point lies strictly above that fraction. -/
lemma leadingDerivative_k5_pos :
    0 < leadingDerivative k5Scale := by
  rw [leadingDerivative, k5Scale_eq]
  norm_num

/-- The leading polynomial is decreasing at the Forty-Seven scale. -/
lemma leadingDerivative_prev47_neg :
    leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative signs at the `k = 5` intermediate fraction and the new scale
bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative k5Scale ∧
      leadingDerivative (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) < 0 :=
  ⟨leadingDerivative_k5_pos, leadingDerivative_new_neg⟩

/-- The new scale is strictly greater than the Forty-Eight scale. -/
lemma prev_scale_lt_new_scale :
    (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) < (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) := by
  norm_num

/-- The previous Forty-Eight scale, the `k = 5` intermediate fraction, the new
scale, and the Forty-Seven scale are strictly increasing. -/
lemma prev_lt_k5_lt_new_lt_prev47 :
    (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) < k5Scale ∧ k5Scale < (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ∧
      (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [k5Scale_eq]; norm_num
  · rw [k5Scale_eq]; norm_num
  · norm_num

lemma k5_derivative_bracket :
    0 < leadingDerivative k5Scale ∧
      leadingDerivative (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) < 0 :=
  ⟨leadingDerivative_k5_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient
`4`) from the Forty-Eight and Forty-Seven convergents. -/
lemma scale_recurrence_num :
    (281882303512001627951689285082765603292476 : ℤ) = 4 * 67673998775872929652125607789931672548083 + 11186308408509909343186853923038913100144 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient
`4`) from the Forty-Eight and Forty-Seven convergents. -/
lemma scale_recurrence_den :
    (257342915429711555605357251474492442530085 : ℤ) = 4 * 61782609006628820837279315769722874158456 + 10212479403196272256239988395600945896261 := by
  norm_num

/-- The new and Forty-Eight continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (281882303512001627951689285082765603292476 : ℤ) * 61782609006628820837279315769722874158456 - 67673998775872929652125607789931672548083 * 257342915429711555605357251474492442530085 = 1 := by
  norm_num

/-- The new and Forty-Seven continued-fraction scales have determinant `-4`. -/
lemma scale_determinant_fortySeven :
    (281882303512001627951689285082765603292476 : ℤ) * 10212479403196272256239988395600945896261 - 11186308408509909343186853923038913100144 * 257342915429711555605357251474492442530085 = -4 := by
  norm_num

/-- The `k = 5` intermediate fraction is the sum of the new and Forty-Eight
convergents. -/
lemma k5_num_eq :
    (349556302287874557603814892872697275840559 : ℤ) = 281882303512001627951689285082765603292476 + 67673998775872929652125607789931672548083 := by
  norm_num

lemma k5_den_eq :
    (319125524436340376442636567244215316688541 : ℤ) = 257342915429711555605357251474492442530085 + 61782609006628820837279315769722874158456 := by
  norm_num

/-- Combined exact certificate for partial quotient `4`: recurrence,
determinants, derivative signs, and strict ordering. -/
theorem partial_quotient_four_certificate :
    (281882303512001627951689285082765603292476 : ℤ) = 4 * 67673998775872929652125607789931672548083 + 11186308408509909343186853923038913100144 ∧
      (257342915429711555605357251474492442530085 : ℤ) = 4 * 61782609006628820837279315769722874158456 + 10212479403196272256239988395600945896261 ∧
      (281882303512001627951689285082765603292476 : ℤ) * 61782609006628820837279315769722874158456 - 67673998775872929652125607789931672548083 * 257342915429711555605357251474492442530085 = 1 ∧
      (281882303512001627951689285082765603292476 : ℤ) * 10212479403196272256239988395600945896261 - 11186308408509909343186853923038913100144 * 257342915429711555605357251474492442530085 = -4 ∧
      0 < leadingDerivative k5Scale ∧
      leadingDerivative (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) < 0 ∧
      0 < leadingDerivative (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ∧
      leadingDerivative (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) < 0 ∧
      (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) < k5Scale ∧ k5Scale < (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ∧
      (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) < (11186308408509909343186853923038913100144 / 10212479403196272256239988395600945896261 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    scale_determinant_fortySeven, leadingDerivative_k5_pos,
    leadingDerivative_new_neg, leadingDerivative_prev_pos,
    leadingDerivative_prev47_neg,
    prev_lt_k5_lt_new_lt_prev47.1, prev_lt_k5_lt_new_lt_prev47.2.1,
    prev_lt_k5_lt_new_lt_prev47.2.2⟩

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
`k = 5` intermediate fraction squared. -/
lemma leadingDerivative_pos_of_k5_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ k5Scale ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < k5Scale ^ 2
  · have hk5Sq : 0 < leadingDerivativeSq (k5Scale ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k5_pos
    exact hk5Sq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = k5Scale ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k5_pos

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- Every critical point of the leading polynomial has its square bracketed by
the `k = 5` intermediate fraction and the new scale. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    k5Scale ^ 2 < s ^ 2 ∧
      s ^ 2 < (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k5Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k5_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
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

/-- The new convergent strictly improves the previous Forty-Eight walk
constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `4`, and the new
scale strictly improves the Forty-Eight walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) < (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083.walkConstant <
        walkConstant :=
  ⟨prev_scale_lt_new_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous Forty-Eight
one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083.policyConstant_eq,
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
    (9374200066401386728290846849855239894115286347490841696475686163593563170048846856074008773826297870033227584143446693746991866164199678555509688636249169061727289860398400236536586523759005375710510286872156783224564779706153130293911122440865998395441806718693291093979837452794764975156 / 14949116037765405488112965010232512335793350749759635372375189911473413752967924485139725167175633778403907788931490571940981943834223965801697810456823892048202451697113169503155498362378937645061383497408110279158676525605234507250705578147053963027634878116423784284380687519933385515625 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (2343550016600346682072711712463809973528821586872710424118921540898390792512211714018502193456574467508306896035861673436747966541049919638877422159062292265431822465099600059134146630939751343927627571718039195806141194926538282573477780610216499598860451679673322773494959363198691243789 / 14949116037765405488112965010232512335793350749759635372375189911473413752967924485139725167175633778403907788931490571940981943834223965801697810456823892048202451697113169503155498362378937645061383497408110279158676525605234507250705578147053963027634878116423784284380687519933385515625 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (2343550016600346682072711712463809973528821586872710424118921540898390792512211714018502193456574467508306896035861673436747966541049919638877422159062292265431822465099600059134146630939751343927627571718039195806141194926538282573477780610216499598860451679673322773494959363198691243789 / 14949116037765405488112965010232512335793350749759635372375189911473413752967924485139725167175633778403907788931490571940981943834223965801697810456823892048202451697113169503155498362378937645061383497408110279158676525605234507250705578147053963027634878116423784284380687519933385515625 : ℝ) := by
  norm_num

/-- The literal walk constant is strictly greater than `3 / 5`. -/
theorem three_fifths_lt_explicit_walkConstant :
    (3 / 5 : ℝ) <
      (9374200066401386728290846849855239894115286347490841696475686163593563170048846856074008773826297870033227584143446693746991866164199678555509688636249169061727289860398400236536586523759005375710510286872156783224564779706153130293911122440865998395441806718693291093979837452794764975156 / 14949116037765405488112965010232512335793350749759635372375189911473413752967924485139725167175633778403907788931490571940981943834223965801697810456823892048202451697113169503155498362378937645061383497408110279158676525605234507250705578147053963027634878116423784284380687519933385515625 : ℝ) := by
  norm_num

/-- Complete exact verification package for the Forty-Nine scale:
determinants, derivative signs, strict improvement of the walk and policy
constants, and the explicit finite-horizon lower bound. -/
theorem scale_forty_nine_verification :
    ((281882303512001627951689285082765603292476 : ℤ) * 61782609006628820837279315769722874158456 - 67673998775872929652125607789931672548083 * 257342915429711555605357251474492442530085 = 1 ∧
      (281882303512001627951689285082765603292476 : ℤ) * 10212479403196272256239988395600945896261 - 11186308408509909343186853923038913100144 * 257342915429711555605357251474492442530085 = -4 ∧
      0 < leadingDerivative k5Scale ∧
      leadingDerivative (281882303512001627951689285082765603292476 / 257342915429711555605357251474492442530085 : ℝ) < 0 ∧
      0 < leadingDerivative (67673998775872929652125607789931672548083 / 61782609006628820837279315769722874158456 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083.walkConstant < walkConstant ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale67673998775872929652125607789931672548083.policyConstant < policyConstant ∧
      (∀ n : ℕ, walkConstant * Real.sqrt n ≤ walk n 0)) :=
  ⟨scale_determinant, scale_determinant_fortySeven, leadingDerivative_k5_pos,
    leadingDerivative_new_neg, leadingDerivative_prev_pos,
    prev_walkConstant_lt_walkConstant, prev_policyConstant_lt_policyConstant,
    walkConstant_mul_sqrt_le_walk⟩

end SafeAgents.Rough.Cap4.LedgerWalk.Scale281882303512001627951689285082765603292476
