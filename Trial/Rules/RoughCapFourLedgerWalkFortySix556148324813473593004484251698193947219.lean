import Trial.Rules.RoughCapFourLedgerWalkFortyFive63341912240437483097168889075034155764

/-!
# Scale Forty-Six for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890) / sqrt n`.

This is the next continued-fraction convergent after the Forty-Five scale,
with exact partial quotient `8` from the Forty-Five and Forty-Four convergents:
`p = 8 * p(Forty-Five) + p(Forty-Four)` and
`q = 8 * q(Forty-Five) + q(Forty-Four)`, with determinant `-1` against
Forty-Five and determinant `8` against Forty-Four.  The derivative of the
leading polynomial is positive at the new scale (the `k = 8` intermediate
fraction) and negative at the previous Forty-Five scale.  It is also negative
at the `k = 9` intermediate fraction
`619490237053911076101653140773228102983 / 565560241623713559291665869374169059351`,
so the unique positive critical point lies strictly between the `k = 8` and
`k = 9` intermediate fractions.  This certifies that the next partial quotient
is exactly `8` without assuming decimal expansions.  Every determinant,
derivative-sign, ordering, and strict-improvement certificate in this file is
an exact rational calculation verified by Lean.

The finite-horizon correction numerator is a nonnegative quadratic in the
horizon `n` for every `n ≥ 2`, and the leading coefficient strictly improves
the Forty-Five walk constant.  This gives an explicit rational no-lot
two-person lower bound for every horizon; it is not a claim about the global
ledger constant or any optimality property.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 556148324813473593004484251698193947219 / 507732587451187299839385396117198780890

/-- The `k = 9` intermediate fraction between the Forty-Five and Forty-Four
convergents, used to pin the next partial quotient at exactly `8`. -/
noncomputable def k9Scale : ℝ := 619490237053911076101653140773228102983 / 565560241623713559291665869374169059351

/-- The leading coefficient at scale
`a = (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (159586402860462898556240518013339773189720065406701061868004682041447341145244331751464686995917556399577210793420395276878953858470023330092684986182368314725040498412127992330343405031116343141042941322422663386426040161915709798776321499071515108584769386906064782679263 / 254493784804238940271757141126704275612389301116643746275881428042363904066002563140925536541249493213399706269750973952979364085757180204503721686844399456266010977020738515498813094153732397037396111144293793417780717941073695045127446378251734859348514093407533056000000 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (159586402860462898556240518013339773189720065406701061868004682041447341145244331751464686995917556399577210793420395276878953858470023330092684986182368314725040498412127992330343405031116343141042941322422663386426040161915709798776321499071515108584769386906064782679263 / 1017975139216955761087028564506817102449557204466574985103525712169455616264010252563702146164997972853598825079003895811917456343028720818014886747377597825064043908082954061995252376614929588149584444577175173671122871764294780180509785513006939437394056373630132224000000 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (16821821778565809755700524379722571850794259748375138410546768880655935122511196808237106750024035270125934607351536262387146268742620954606438404019361083410578651104480915771935372503850417231026804256415356722453966806259487143090526464146947837066345090673782841008617 / 63623446201059735067939285281676068903097325279160936568970357010590976016500640785231384135312373303349926567437743488244841021439295051125930421711099864066502744255184628874703273538433099259349027786073448354445179485268423761281861594562933714837128523351883264000000 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-25184443167769547751382234491242618898614796328440473445825262806256142678085162477634647676058050678464690415546769283542867396845478824704482775648182586829642912378713454969365137063127515122688265612275023979878128758384817967395744389605104559926136967880347976196977 / 45445318715042667905670918058340049216498089485114954692121683578993554297500457703736702953794552359535661833884102491603457872456639322232807444079357045761787674467989020624788052527452213756677876990052463110317985346620302686629901138973524082026520373822773760000000 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (279758541573874693252956347366679922967848390212741801932173937330927074260375486623380427203648395565058052804731192292220311668254808589983743875558379183224910481329752203711680206400426078604464034831946595259845234223389354764548151702652860990841316763957415351440363 / 556705154259272681844468746214665602902101596192658194978490623842671040144380606870774611183983266404311857465080255522142358937593831697351891189972123810581899012232865502653653643461289618519303993128142673101395320496098707911216288952425670004824874579328978560000000 : ℝ)

lemma scale_eq : scale = (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) := rfl

lemma k9Scale_eq : k9Scale = (619490237053911076101653140773228102983 / 565560241623713559291665869374169059351 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (159586402860462898556240518013339773189720065406701061868004682041447341145244331751464686995917556399577210793420395276878953858470023330092684986182368314725040498412127992330343405031116343141042941322422663386426040161915709798776321499071515108584769386906064782679263 / 254493784804238940271757141126704275612389301116643746275881428042363904066002563140925536541249493213399706269750973952979364085757180204503721686844399456266010977020738515498813094153732397037396111144293793417780717941073695045127446378251734859348514093407533056000000 : ℝ) := rfl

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

/-- The leading polynomial is increasing at the new (lower) continued-fraction
scale. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous Forty-Five
continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the `k = 9` intermediate fraction,
so the critical point lies strictly below that fraction. -/
lemma leadingDerivative_k9_neg :
    leadingDerivative k9Scale < 0 := by
  rw [leadingDerivative, k9Scale_eq]
  norm_num

/-- The derivative signs at the new and previous scales bracket a critical
point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ∧
      leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_prev_neg⟩

/-- The new scale is strictly smaller than the Forty-Five scale. -/
lemma scale_lt_prev_scale :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) := by
  norm_num

/-- The new scale, the `k = 9` intermediate fraction, and the Forty-Five
scale are strictly increasing. -/
lemma new_lt_k9_lt_prev :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < k9Scale ∧ k9Scale < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) := by
  constructor
  · rw [k9Scale_eq]; norm_num
  · rw [k9Scale_eq]; norm_num

lemma k9_derivative_bracket :
    0 < leadingDerivative (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ∧
      leadingDerivative k9Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k9_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient
`8`) from the Forty-Five and Forty-Four convergents. -/
lemma scale_recurrence_num :
    (556148324813473593004484251698193947219 : ℤ) = 8 * 63341912240437483097168889075034155764 + 49413026889973728227133139097920701107 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient
`8`) from the Forty-Five and Forty-Four convergents. -/
lemma scale_recurrence_den :
    (507732587451187299839385396117198780890 : ℤ) = 8 * 57827654172526259452280473256970278461 + 45111354070977224221141610061436553202 := by
  norm_num

/-- The new and Forty-Five continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (556148324813473593004484251698193947219 : ℤ) * 57827654172526259452280473256970278461 - 63341912240437483097168889075034155764 * 507732587451187299839385396117198780890 = -1 := by
  norm_num

/-- The new and Forty-Four continued-fraction scales have determinant `8`. -/
lemma scale_determinant_fortyFour :
    (556148324813473593004484251698193947219 : ℤ) * 45111354070977224221141610061436553202 - 49413026889973728227133139097920701107 * 507732587451187299839385396117198780890 = 8 := by
  norm_num

/-- The `k = 9` intermediate fraction is the sum of the new and Forty-Five
convergents. -/
lemma k9_num_eq :
    (619490237053911076101653140773228102983 : ℤ) = 556148324813473593004484251698193947219 + 63341912240437483097168889075034155764 := by
  norm_num

lemma k9_den_eq :
    (565560241623713559291665869374169059351 : ℤ) = 507732587451187299839385396117198780890 + 57827654172526259452280473256970278461 := by
  norm_num

/-- Combined exact certificate for partial quotient `8`: recurrence,
determinants, derivative signs, and strict ordering. -/
theorem partial_quotient_eight_certificate :
    (556148324813473593004484251698193947219 : ℤ) = 8 * 63341912240437483097168889075034155764 + 49413026889973728227133139097920701107 ∧
      (507732587451187299839385396117198780890 : ℤ) = 8 * 57827654172526259452280473256970278461 + 45111354070977224221141610061436553202 ∧
      (556148324813473593004484251698193947219 : ℤ) * 57827654172526259452280473256970278461 - 63341912240437483097168889075034155764 * 507732587451187299839385396117198780890 = -1 ∧
      (556148324813473593004484251698193947219 : ℤ) * 45111354070977224221141610061436553202 - 49413026889973728227133139097920701107 * 507732587451187299839385396117198780890 = 8 ∧
      0 < leadingDerivative (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ∧
      leadingDerivative k9Scale < 0 ∧
      leadingDerivative (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) < 0 ∧
      (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < k9Scale ∧
      k9Scale < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    scale_determinant_fortyFour, leadingDerivative_new_pos,
    leadingDerivative_k9_neg, leadingDerivative_prev_neg,
    new_lt_k9_lt_prev.1, new_lt_k9_lt_prev.2⟩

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
    (hs : s ^ 2 ≤ (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
previous Forty-Five scale squared. -/
lemma leadingDerivative_neg_of_prev_sq_le {s : ℝ}
    (hs : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 < s ^ 2
  · have hprevSq : leadingDerivativeSq ((63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hprevSq
  · have heq : s ^ 2 = (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_neg

/-- Every critical point of the leading polynomial has its square bracketed by
the new (lower) and previous Forty-Five (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_prev_sq_le hle'
    linarith

/-- The leading derivative is negative at every scale with `s²` at least the
`k = 9` intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k9_sq_le {s : ℝ}
    (hs : k9Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k9Scale ^ 2 < s ^ 2
  · have hk9Sq : leadingDerivativeSq (k9Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k9_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk9Sq
  · have heq : s ^ 2 = k9Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k9_neg

/-- Every critical point of the leading polynomial has its square strictly
between the new `k = 8` intermediate fraction and the `k = 9` intermediate
fraction. -/
theorem critical_sq_bracket_k9 {s : ℝ} (hroot : leadingDerivative s = 0) :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) ^ 2 < s ^ 2 ∧ s ^ 2 < k9Scale ^ 2 := by
  constructor
  · exact (critical_sq_bracket hroot).1
  · by_contra hle
    have hle' : k9Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k9_sq_le hle'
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

/-- The new convergent strictly improves the previous Forty-Five walk
constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale63341912240437483097168889075034155764.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale63341912240437483097168889075034155764.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale63341912240437483097168889075034155764.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `8`, and the new
scale strictly improves the Forty-Five walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (556148324813473593004484251698193947219 / 507732587451187299839385396117198780890 : ℝ) < (63341912240437483097168889075034155764 / 57827654172526259452280473256970278461 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale63341912240437483097168889075034155764.walkConstant <
        walkConstant :=
  ⟨scale_lt_prev_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous Forty-Five
one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale63341912240437483097168889075034155764.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale63341912240437483097168889075034155764.policyConstant_eq,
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
    (159586402860462898556240518013339773189720065406701061868004682041447341145244331751464686995917556399577210793420395276878953858470023330092684986182368314725040498412127992330343405031116343141042941322422663386426040161915709798776321499071515108584769386906064782679263 / 254493784804238940271757141126704275612389301116643746275881428042363904066002563140925536541249493213399706269750973952979364085757180204503721686844399456266010977020738515498813094153732397037396111144293793417780717941073695045127446378251734859348514093407533056000000 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (159586402860462898556240518013339773189720065406701061868004682041447341145244331751464686995917556399577210793420395276878953858470023330092684986182368314725040498412127992330343405031116343141042941322422663386426040161915709798776321499071515108584769386906064782679263 / 1017975139216955761087028564506817102449557204466574985103525712169455616264010252563702146164997972853598825079003895811917456343028720818014886747377597825064043908082954061995252376614929588149584444577175173671122871764294780180509785513006939437394056373630132224000000 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (159586402860462898556240518013339773189720065406701061868004682041447341145244331751464686995917556399577210793420395276878953858470023330092684986182368314725040498412127992330343405031116343141042941322422663386426040161915709798776321499071515108584769386906064782679263 / 1017975139216955761087028564506817102449557204466574985103525712169455616264010252563702146164997972853598825079003895811917456343028720818014886747377597825064043908082954061995252376614929588149584444577175173671122871764294780180509785513006939437394056373630132224000000 : ℝ) := by
  norm_num

/-- The literal walk constant is strictly greater than `3 / 5`. -/
theorem three_fifths_lt_explicit_walkConstant :
    (3 / 5 : ℝ) <
      (159586402860462898556240518013339773189720065406701061868004682041447341145244331751464686995917556399577210793420395276878953858470023330092684986182368314725040498412127992330343405031116343141042941322422663386426040161915709798776321499071515108584769386906064782679263 / 254493784804238940271757141126704275612389301116643746275881428042363904066002563140925536541249493213399706269750973952979364085757180204503721686844399456266010977020738515498813094153732397037396111144293793417780717941073695045127446378251734859348514093407533056000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale556148324813473593004484251698193947219
