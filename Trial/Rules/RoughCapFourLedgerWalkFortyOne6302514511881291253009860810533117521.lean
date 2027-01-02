import Trial.Rules.RoughCapFourLedgerWalkForty1323856326701172364016028356047219615

/-!
# Scale Forty-One for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834) / sqrt n`.

This convergent has partial quotient `4` from the Forty and Thirty-Nine
convergents.  The exact integer certificates are
`p = 4 * p(Forty) + p(Thirty-Nine)`,
`q = 4 * q(Forty) + q(Thirty-Nine)` and determinant `1`.
The derivative of the leading polynomial is negative at the new (upper) scale,
which is the `k = 4` intermediate fraction between the Forty and Thirty-Nine
scales, while it is positive at the `k = 5` intermediate fraction
`7626370838582463617025889166580337136 / 6962453766330118527725020474835377425` and
at the Forty scale.  Thus the unique positive critical point lies strictly between the
`k = 5` and `k = 4` intermediate fractions, confirming that the next partial quotient
is exactly `4` (not assumed from an approximate expansion).  All determinant,
derivative-sign, and strict-improvement certificates in this file are exact rational
calculations.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`, and the
leading coefficient strictly improves the Forty walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about the
global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale6302514511881291253009860810533117521

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 6302514511881291253009860810533117521 / 5753846335218916703413842720698347834

/-- The `k = 5` intermediate fraction between the Forty and Thirty-Nine
convergents, used to certify that the next partial quotient is exactly `4`. -/
noncomputable def k5Scale : ℝ := 7626370838582463617025889166580337136 / 6962453766330118527725020474835377425

/-- The leading coefficient at scale
`a = (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (3351710386214436284650604021988831151269008698865846439340337684919972395879320666977635637886579101068054108262476764757287926492119540054111412494376559558033354995354430051686876916695508215821963289435138968348129103618967515077358397602414185115033098870943 / 5345000867656721750297059146063388427537101719307106068016929929505294381314168435271707333970926672845511073945638760948856808875125278745677745313782780886275718832998024684360901355851774534286267140414109408386098093375323445244214972806420517196439135846400 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (3351710386214436284650604021988831151269008698865846439340337684919972395879320666977635637886579101068054108262476764757287926492119540054111412494376559558033354995354430051686876916695508215821963289435138968348129103618967515077358397602414185115033098870943 / 21380003470626887001188236584253553710148406877228424272067719718021177525256673741086829335883706691382044295782555043795427235500501114982710981255131123545102875331992098737443605423407098137145068561656437633544392373501293780976859891225682068785756543385600 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (353299991475875814160561548693754198109824039827854790965040583068287966887498275824435931385354858927332320069554861898505698809738746401997087384776849549590140264724875900664424405564965818712084492543442897208367336823646421508299086049880059939413949205353 / 1336250216914180437574264786515847106884275429826776517004232482376323595328542108817926833492731668211377768486409690237214202218781319686419436328445695221568929708249506171090225338962943633571566785103527352096524523343830861311053743201605129299109783961600 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-148102020614306573824878391645352209910314626932492291979459833721462781453670972849069948295844651456492396572378509393619721856062779691243794691806967161063885658668854165702092336046726858412850688229470228090050120211085997374123448524532699281564977365743 / 267250043382836087514852957303169421376855085965355303400846496475264719065708421763585366698546333642275553697281938047442840443756263937283887265689139044313785941649901234218045067792588726714313357020705470419304904668766172262210748640321025859821956792320 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (6714998217666640555654238062577465140740285157697426306778675614403497029823879738490742215228008866574627552282352761528301776738216949075266080730293925222132736101760315125247346938951536548035694458858876775657330153932029999762530340108504054014653637697 / 13362502169141804375742647865158471068842754298267765170042324823763235953285421088179268334927316682113777684864096902372142022187813196864194363284456952215689297082495061710902253389629436335715667851035273520965245233438308613110537432016051292991097839616 : ℝ)

lemma scale_eq : scale = (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) := rfl

lemma k5Scale_eq : k5Scale = (7626370838582463617025889166580337136 / 6962453766330118527725020474835377425 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (3351710386214436284650604021988831151269008698865846439340337684919972395879320666977635637886579101068054108262476764757287926492119540054111412494376559558033354995354430051686876916695508215821963289435138968348129103618967515077358397602414185115033098870943 / 5345000867656721750297059146063388427537101719307106068016929929505294381314168435271707333970926672845511073945638760948856808875125278745677745313782780886275718832998024684360901355851774534286267140414109408386098093375323445244214972806420517196439135846400 : ℝ) := rfl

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
    leadingDerivative (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Forty)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is positive at the `k = 5` intermediate fraction,
so the critical point lies above that fraction. -/
lemma leadingDerivative_k5_pos :
    0 < leadingDerivative k5Scale := by
  rw [leadingDerivative, k5Scale_eq]
  norm_num

/-- The derivative is negative at the new scale and positive at the previous
(Forty) scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) < 0 ∧
      0 < leadingDerivative (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) :=
  ⟨leadingDerivative_new_neg, leadingDerivative_prev_pos⟩

/-- The previous (Forty) scale is strictly smaller than the new (Forty-One)
scale, so the derivative signs bracket the critical point in increasing order. -/
lemma prev_scale_lt_new_scale :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) <
      (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) := by
  norm_num

lemma prev_lt_k5 :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) < k5Scale := by
  rw [k5Scale_eq]
  norm_num

lemma k5_lt_new :
    k5Scale < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) := by
  rw [k5Scale_eq]
  norm_num

/-- The previous (Forty) scale, the `k = 5` intermediate fraction, and the new
scale are strictly increasing. -/
lemma prev_lt_k5_lt_new :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) < k5Scale ∧
      k5Scale < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) :=
  ⟨prev_lt_k5, k5_lt_new⟩

lemma k5_derivative_bracket :
    0 < leadingDerivative k5Scale ∧
      leadingDerivative (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) < 0 :=
  ⟨leadingDerivative_k5_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 4)
from the Forty and Thirty-Nine convergents. -/
lemma scale_recurrence_num :
    (6302514511881291253009860810533117521 : ℤ) = 4 * 1323856326701172364016028356047219615 + 1007089205076601796945747386344239061 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 4)
from the Forty and Thirty-Nine convergents. -/
lemma scale_recurrence_den :
    (5753846335218916703413842720698347834 : ℤ) = 4 * 1208607431111201824311177754137029591 + 919416610774109406169131704150229470 := by
  norm_num

/-- The new and Forty continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (6302514511881291253009860810533117521 : ℤ) * 1208607431111201824311177754137029591 - 1323856326701172364016028356047219615 * 5753846335218916703413842720698347834 = 1 := by
  norm_num

/-- The new and Thirty-Nine continued-fraction scales have determinant `-4`. -/
lemma scale_determinant_thirtyNine :
    (6302514511881291253009860810533117521 : ℤ) * 919416610774109406169131704150229470 - 1007089205076601796945747386344239061 * 5753846335218916703413842720698347834 = -4 := by
  norm_num

/-- The `k = 5` intermediate fraction is the sum of the new and Forty
convergents. -/
lemma k5_num_eq :
    (7626370838582463617025889166580337136 : ℤ) = 6302514511881291253009860810533117521 + 1323856326701172364016028356047219615 := by
  norm_num

lemma k5_den_eq :
    (6962453766330118527725020474835377425 : ℤ) = 5753846335218916703413842720698347834 + 1208607431111201824311177754137029591 := by
  norm_num

/-- Combined exact certificate for the partial quotient `4`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_four_certificate :
    (6302514511881291253009860810533117521 : ℤ) = 4 * 1323856326701172364016028356047219615 + 1007089205076601796945747386344239061 ∧
      (5753846335218916703413842720698347834 : ℤ) = 4 * 1208607431111201824311177754137029591 + 919416610774109406169131704150229470 ∧
      (6302514511881291253009860810533117521 : ℤ) * 1208607431111201824311177754137029591 - 1323856326701172364016028356047219615 * 5753846335218916703413842720698347834 = 1 ∧
      leadingDerivative (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) < 0 ∧
      0 < leadingDerivative k5Scale ∧
      (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) < k5Scale ∧
      k5Scale < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_neg, leadingDerivative_k5_pos,
    prev_lt_k5, k5_lt_new⟩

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
    (hs : (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Forty) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every critical point of the leading polynomial has its square in the bracket
between the previous (Forty) and new (Forty-One) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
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

/-- Every critical point of the leading polynomial has its square between the
`k = 5` intermediate fraction and the new `k = 4` intermediate fraction. -/
theorem critical_sq_bracket_k5 {s : ℝ} (hroot : leadingDerivative s = 0) :
    k5Scale ^ 2 < s ^ 2 ∧
      s ^ 2 < (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k5Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k5_sq_le hle'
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
`1323856326701172364016028356047219615 / 1208607431111201824311177754137029591` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1323856326701172364016028356047219615.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1323856326701172364016028356047219615.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale1323856326701172364016028356047219615.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `4`, and the new
scale strictly improves the Forty walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (1323856326701172364016028356047219615 / 1208607431111201824311177754137029591 : ℝ) <
      (6302514511881291253009860810533117521 / 5753846335218916703413842720698347834 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale1323856326701172364016028356047219615.walkConstant < walkConstant :=
  ⟨prev_scale_lt_new_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`1323856326701172364016028356047219615 / 1208607431111201824311177754137029591` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1323856326701172364016028356047219615.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1323856326701172364016028356047219615.policyConstant_eq,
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
    ((3351710386214436284650604021988831151269008698865846439340337684919972395879320666977635637886579101068054108262476764757287926492119540054111412494376559558033354995354430051686876916695508215821963289435138968348129103618967515077358397602414185115033098870943 / 5345000867656721750297059146063388427537101719307106068016929929505294381314168435271707333970926672845511073945638760948856808875125278745677745313782780886275718832998024684360901355851774534286267140414109408386098093375323445244214972806420517196439135846400 : ℝ)) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        ((3351710386214436284650604021988831151269008698865846439340337684919972395879320666977635637886579101068054108262476764757287926492119540054111412494376559558033354995354430051686876916695508215821963289435138968348129103618967515077358397602414185115033098870943 / 21380003470626887001188236584253553710148406877228424272067719718021177525256673741086829335883706691382044295782555043795427235500501114982710981255131123545102875331992098737443605423407098137145068561656437633544392373501293780976859891225682068785756543385600 : ℝ)) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      ((3351710386214436284650604021988831151269008698865846439340337684919972395879320666977635637886579101068054108262476764757287926492119540054111412494376559558033354995354430051686876916695508215821963289435138968348129103618967515077358397602414185115033098870943 / 21380003470626887001188236584253553710148406877228424272067719718021177525256673741086829335883706691382044295782555043795427235500501114982710981255131123545102875331992098737443605423407098137145068561656437633544392373501293780976859891225682068785756543385600 : ℝ)) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale6302514511881291253009860810533117521
