import Trial.Rules.RoughCapFourLedgerWalkTwentySix33388111314078024031183577609525

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (43260115977935612961709477602154 / 39494087528326888068085310017687) / sqrt n`.
This is the true next continued-fraction convergent after Twenty-Six and
Twenty-Five: its partial quotient is `1`, so it is
`p(Twenty-Six) + p(Twenty-Five)` over the corresponding denominator.
The next partial quotient `1` was checked at high precision by expanding the
positive root of the derivative polynomial (with an exact rational bisection
bracket), not assumed from the preceding step.
The Twenty-Six (lower) scale and the new (upper) scale bracket the unique
positive critical point of the leading polynomial: the derivative is positive
at the Twenty-Six scale and negative at the new scale.

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Twenty-Six walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale43260115977935612961709477602154

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 43260115977935612961709477602154 / 39494087528326888068085310017687

/-- The leading coefficient at scale
`a = (43260115977935612961709477602154 / 39494087528326888068085310017687) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (2349542494143063747326582007756475020422246121924546423275949639181807632006533066068701064190580121000562042844618525525825882481155067786117989436294438142059776526155742371022285071044202814480645184673087824144557255221 / 3746835264002298669201689921454143699691258836356342979819812757161581640759192862031594279108647227171517748979416336349274879038387786214063599144783791003774360651210247293605833217402178797536940779736615989672512914575 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (2349542494143063747326582007756475020422246121924546423275949639181807632006533066068701064190580121000562042844618525525825882481155067786117989436294438142059776526155742371022285071044202814480645184673087824144557255221 / 14987341056009194676806759685816574798765035345425371919279251028646326563036771448126377116434588908686070995917665345397099516153551144856254396579135164015097442604840989174423332869608715190147763118946463958690051658300 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (3962601764482378266928121196737692179727588750665134916605991334238970485688762024212921472759603699321971223834977491939838588387771719329045579648436638742017019699876176880200327967943388768650212203285988288566162051973 / 14987341056009194676806759685816574798765035345425371919279251028646326563036771448126377116434588908686070995917665345397099516153551144856254396579135164015097442604840989174423332869608715190147763118946463958690051658300 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-830553838620357933709169649752339654678431346341869264647605842437309713740586945166640129654187788531383084267062290985803130417710694153808364015813460834243311487205082978732623234101802688980643354080608790156774259591 / 1498734105600919467680675968581657479876503534542537191927925102864632656303677144812637711643458890868607099591766534539709951615355114485625439657913516401509744260484098917442333286960871519014776311894646395869005165830 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (75315212079870013824227291886518946929559602676289728386804954006560542987843059265346022636059520898913234339148734985130600365530874646299467135677530197776657338144563730621225973178095784801733044778840748528411855002 / 149873410560091946768067596858165747987650353454253719192792510286463265630367714481263771164345889086860709959176653453970995161535511448562543965791351640150974426048409891744233328696087151901477631189464639586900516583 : ℝ)

lemma scale_eq : scale = (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (2349542494143063747326582007756475020422246121924546423275949639181807632006533066068701064190580121000562042844618525525825882481155067786117989436294438142059776526155742371022285071044202814480645184673087824144557255221 / 3746835264002298669201689921454143699691258836356342979819812757161581640759192862031594279108647227171517748979416336349274879038387786214063599144783791003774360651210247293605833217402178797536940779736615989672512914575 : ℝ) := rfl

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

/-- The leading polynomial is increasing at the previous (Twenty-Six) scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the new (upper) continued-fraction scale. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative is positive at the Twenty-Six scale and negative at the new
scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ∧
      leadingDerivative (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The new scale is strictly larger than the Twenty-Six scale, so the two
derivative signs bracket the critical point in increasing order. -/
lemma prev_scale_lt_scale :
    (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) < (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents Twenty-Six and Twenty-Five. -/
lemma scale_recurrence_num :
    (43260115977935612961709477602154 : ℤ) = 1 * 33388111314078024031183577609525 + 9872004663857588930525899992629 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents Twenty-Six and Twenty-Five. -/
lemma scale_recurrence_den :
    (39494087528326888068085310017687 : ℤ) = 1 * 30481494578430493547390683730394 + 9012592949896394520694626287293 := by
  norm_num

/-- The new and Twenty-Six continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (43260115977935612961709477602154 : ℤ) * 30481494578430493547390683730394 - 33388111314078024031183577609525 * 39494087528326888068085310017687 = 1 := by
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
Twenty-Six scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2 := le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- The leading derivative is negative at every scale with `s²` at least the
new scale squared. -/
lemma leadingDerivative_neg_of_new_sq_le {s : ℝ}
    (hs : (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- Every critical point of the leading polynomial has its square in the bracket
between the Twenty-Six (lower) and new (upper) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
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
`33388111314078024031183577609525 / 30481494578430493547390683730394` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale33388111314078024031183577609525.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale33388111314078024031183577609525.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale33388111314078024031183577609525.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction partial quotient is `1`, so the new scale is
the mediant `p(Twenty-Six) + p(Twenty-Five)` over the corresponding
denominator.  It is a strict improvement (proved above), unlike the
partial-quotient-one candidate rejected at the previous step. -/
theorem new_scale_is_next_convergent_improvement :
    (33388111314078024031183577609525 / 30481494578430493547390683730394 : ℝ) < (43260115977935612961709477602154 / 39494087528326888068085310017687 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale33388111314078024031183577609525.walkConstant < walkConstant :=
  ⟨prev_scale_lt_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`33388111314078024031183577609525 / 30481494578430493547390683730394` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale33388111314078024031183577609525.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale33388111314078024031183577609525.policyConstant_eq,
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
    (2349542494143063747326582007756475020422246121924546423275949639181807632006533066068701064190580121000562042844618525525825882481155067786117989436294438142059776526155742371022285071044202814480645184673087824144557255221 / 3746835264002298669201689921454143699691258836356342979819812757161581640759192862031594279108647227171517748979416336349274879038387786214063599144783791003774360651210247293605833217402178797536940779736615989672512914575 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (2349542494143063747326582007756475020422246121924546423275949639181807632006533066068701064190580121000562042844618525525825882481155067786117989436294438142059776526155742371022285071044202814480645184673087824144557255221 / 14987341056009194676806759685816574798765035345425371919279251028646326563036771448126377116434588908686070995917665345397099516153551144856254396579135164015097442604840989174423332869608715190147763118946463958690051658300 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (2349542494143063747326582007756475020422246121924546423275949639181807632006533066068701064190580121000562042844618525525825882481155067786117989436294438142059776526155742371022285071044202814480645184673087824144557255221 / 14987341056009194676806759685816574798765035345425371919279251028646326563036771448126377116434588908686070995917665345397099516153551144856254396579135164015097442604840989174423332869608715190147763118946463958690051658300 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale43260115977935612961709477602154
