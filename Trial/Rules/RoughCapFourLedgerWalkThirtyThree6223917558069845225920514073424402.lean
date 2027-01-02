import Trial.Rules.RoughCapFourLedgerWalkThirtyTwo2644083459280235830692175744265317

/-!
# Scale Thirty-Three for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (6223917558069845225920514073424402 / 5682091673838158093589267381214391) / sqrt n`.

This convergent has partial quotient `2` from the Thirty-Two and Thirty-One
convergents: `p = 2 * p(Thirty-Two) + p(Thirty-One)` and similarly for `q`.
Its determinant with Thirty-Two is `+1`.  The derivative of the leading
polynomial is negative at the new (higher) scale and positive at the `k = 3`
intermediate fraction `8868001017350081056612689817689719 / 8095993283031167111163003885480065`;
it is also positive at Thirty-Two.  Thus the unique positive critical point
lies strictly between the `k = 3` intermediate fraction and the new scale,
confirming that the partial quotient is exactly `2` (not assumed from an
approximate expansion).

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-Two walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale6223917558069845225920514073424402

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 6223917558069845225920514073424402 / 5682091673838158093589267381214391

/-- The `k = 3` intermediate fraction between the Thirty-Two and new
convergents, used to certify that the partial quotient is exactly `2`. -/
noncomputable def k3Scale : ℝ := 8868001017350081056612689817689719 / 8095993283031167111163003885480065

/-- The leading coefficient at scale
`a = (6223917558069845225920514073424402 / 5682091673838158093589267381214391) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (2997894654159234567184023103219122446543904792879579014618359543192349019379421771365245725379801703031201091225783301481696987698365549814880487536998252768924018503728152360944394458750869117944716867013557733902717593773265384984062422 / 4780767930764584392492528727972025851360738018086731339610886810970589188117056091680588436233595170561758377251513491657663591197015753734799879675636293074650835118358322124532159194026595071989496341347244649547237239802565022885745775 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (1498947327079617283592011551609561223271952396439789507309179771596174509689710885682622862689900851515600545612891650740848493849182774907440243768499126384462009251864076180472197229375434558972358433506778866951358796886632692492031211 / 9561535861529168784985057455944051702721476036173462679221773621941178376234112183361176872467190341123516754503026983315327182394031507469599759351272586149301670236716644249064318388053190143978992682694489299094474479605130045771491550 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (5056074821339379891128373429431101950549582429914343608975216833019452556074023457538983141124951001981432773946010932318663253594535230527004007235823160168681620546081261072607491626897573323995995487058516274488092907664680505935319481 / 19123071723058337569970114911888103405442952072346925358443547243882356752468224366722353744934380682247033509006053966630654364788063014939199518702545172298603340473433288498128636776106380287957985365388978598188948959210260091542983100 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-1059743724149809634243733053654011284541577363255211586870820956667270907923362929036066509090481810488088929063937042399208595120486296179248192411700769675355358829855217101158555976005840063933539248749191838638254746714410459850346587 / 1912307172305833756997011491188810340544295207234692535844354724388235675246822436672235374493438068224703350900605396663065436478806301493919951870254517229860334047343328849812863677610638028795798536538897859818894895921026009154298310 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (96098313707435816985788423100996477912240290041152522243855769867781799558295162163760956670847362463832634116946581312175302023061752570381112639580020112822136210185193260578312858018266282315343608552010102687532357817601876849263634 / 191230717230583375699701149118881034054429520723469253584435472438823567524682243667223537449343806822470335090060539666306543647880630149391995187025451722986033404734332884981286367761063802879579853653889785981889489592102600915429831 : ℝ)

lemma scale_eq : scale = (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) := rfl

lemma k3Scale_eq : k3Scale = (8868001017350081056612689817689719 / 8095993283031167111163003885480065 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (2997894654159234567184023103219122446543904792879579014618359543192349019379421771365245725379801703031201091225783301481696987698365549814880487536998252768924018503728152360944394458750869117944716867013557733902717593773265384984062422 / 4780767930764584392492528727972025851360738018086731339610886810970589188117056091680588436233595170561758377251513491657663591197015753734799879675636293074650835118358322124532159194026595071989496341347244649547237239802565022885745775 : ℝ) := rfl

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

/-- The leading polynomial is decreasing at the new (higher)
continued-fraction scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Thirty-Two)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is also increasing at the `k = 3` intermediate
fraction, so the critical point lies above that fraction. -/
lemma leadingDerivative_k3_pos :
    0 < leadingDerivative k3Scale := by
  rw [leadingDerivative, k3Scale_eq]
  norm_num

/-- The derivative is positive at the previous scale and negative at the new
scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ∧
      leadingDerivative (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The previous (Thirty-Two) scale is strictly smaller than the new scale,
so the two derivative signs bracket the critical point in increasing order. -/
lemma prev_scale_lt_scale :
    (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) := by
  norm_num

/-- The new scale is the `k = 2` intermediate fraction and `k3Scale` is the
`k = 3` intermediate fraction; the critical point is bracketed above `k3Scale`
and `k3Scale` lies strictly between the previous scale and the new scale. -/
lemma prev_lt_k3_lt_new :
    (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) < k3Scale ∧
      k3Scale < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) := by
  constructor
  · rw [k3Scale_eq]; norm_num
  · rw [k3Scale_eq]; norm_num

lemma k3_derivative_bracket :
    0 < leadingDerivative k3Scale ∧
      leadingDerivative (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) < 0 :=
  ⟨leadingDerivative_k3_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 2)
from the Thirty-Two and Thirty-One convergents. -/
lemma scale_recurrence_num :
    (6223917558069845225920514073424402 : ℤ) = 2 * 2644083459280235830692175744265317 + 935750639509373564536162584893768 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 2)
from the Thirty-Two and Thirty-One convergents. -/
lemma scale_recurrence_den :
    (5682091673838158093589267381214391 : ℤ) = 2 * 2413901609193009017573736504265674 + 854288455452140058441794372683043 := by
  norm_num

/-- The new and Thirty-Two continued-fraction scales have determinant `+1`. -/
lemma scale_determinant :
    (6223917558069845225920514073424402 : ℤ) * 2413901609193009017573736504265674 - 2644083459280235830692175744265317 * 5682091673838158093589267381214391 = 1 := by
  norm_num

/-- The `k = 3` intermediate fraction is the sum of the new and Thirty-Two
convergents. -/
lemma k3_num_eq :
    (8868001017350081056612689817689719 : ℤ) = 6223917558069845225920514073424402 + 2644083459280235830692175744265317 := by
  norm_num

lemma k3_den_eq :
    (8095993283031167111163003885480065 : ℤ) = 5682091673838158093589267381214391 + 2413901609193009017573736504265674 := by
  norm_num

/-- Combined exact certificate for the partial quotient `2`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_two_certificate :
    (6223917558069845225920514073424402 : ℤ) = 2 * 2644083459280235830692175744265317 + 935750639509373564536162584893768 ∧
      (5682091673838158093589267381214391 : ℤ) = 2 * 2413901609193009017573736504265674 + 854288455452140058441794372683043 ∧
      (6223917558069845225920514073424402 : ℤ) * 2413901609193009017573736504265674 - 2644083459280235830692175744265317 * 5682091673838158093589267381214391 = 1 ∧
      leadingDerivative (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) < 0 ∧
      0 < leadingDerivative k3Scale ∧
      (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) < k3Scale ∧
      k3Scale < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_neg, leadingDerivative_k3_pos,
    prev_lt_k3_lt_new.1, prev_lt_k3_lt_new.2⟩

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
    (hs : (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Thirty-Two) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every critical point of the leading polynomial has its square in the bracket
between the previous (Thirty-Two) and new (higher) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
    linarith

/-- The leading derivative is positive at every scale with `s²` at most the
`k = 3` intermediate fraction squared. -/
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

/-- Every critical point of the leading polynomial has its square between the
`k = 3` intermediate fraction and the new `k = 2` intermediate fraction. -/
theorem critical_sq_bracket_k3 {s : ℝ} (hroot : leadingDerivative s = 0) :
    k3Scale ^ 2 < s ^ 2 ∧
      s ^ 2 < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k3Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k3_sq_le hle'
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
`2644083459280235830692175744265317 / 2413901609193009017573736504265674` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2644083459280235830692175744265317.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale2644083459280235830692175744265317.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale2644083459280235830692175744265317.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `2`, and the new
scale strictly improves the Thirty-Two walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) < (6223917558069845225920514073424402 / 5682091673838158093589267381214391 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale2644083459280235830692175744265317.walkConstant < walkConstant :=
  ⟨prev_scale_lt_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`2644083459280235830692175744265317 / 2413901609193009017573736504265674` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2644083459280235830692175744265317.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale2644083459280235830692175744265317.policyConstant_eq,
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
    (2997894654159234567184023103219122446543904792879579014618359543192349019379421771365245725379801703031201091225783301481696987698365549814880487536998252768924018503728152360944394458750869117944716867013557733902717593773265384984062422 / 4780767930764584392492528727972025851360738018086731339610886810970589188117056091680588436233595170561758377251513491657663591197015753734799879675636293074650835118358322124532159194026595071989496341347244649547237239802565022885745775 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (1498947327079617283592011551609561223271952396439789507309179771596174509689710885682622862689900851515600545612891650740848493849182774907440243768499126384462009251864076180472197229375434558972358433506778866951358796886632692492031211 / 9561535861529168784985057455944051702721476036173462679221773621941178376234112183361176872467190341123516754503026983315327182394031507469599759351272586149301670236716644249064318388053190143978992682694489299094474479605130045771491550 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < (1498947327079617283592011551609561223271952396439789507309179771596174509689710885682622862689900851515600545612891650740848493849182774907440243768499126384462009251864076180472197229375434558972358433506778866951358796886632692492031211 / 9561535861529168784985057455944051702721476036173462679221773621941178376234112183361176872467190341123516754503026983315327182394031507469599759351272586149301670236716644249064318388053190143978992682694489299094474479605130045771491550 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale6223917558069845225920514073424402
