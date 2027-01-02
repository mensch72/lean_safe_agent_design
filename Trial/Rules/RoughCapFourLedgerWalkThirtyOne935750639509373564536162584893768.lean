import Trial.Rules.RoughCapFourLedgerWalkThirty772582180261488701619850574477781

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (935750639509373564536162584893768 / 854288455452140058441794372683043) / sqrt n`.

This convergent has partial quotient `1` from the Thirty and Twenty-Nine
convergents.  The exact integer certificates are
`p = 1 * p(Thirty) + p(Twenty-Nine)`,
`q = 1 * q(Thirty) + q(Twenty-Nine)` and determinant `+1`.
The derivative of the leading polynomial is negative at the new (higher) scale,
which is the `k = 1` intermediate fraction between the Twenty-Nine and
Thirty scales, while it is positive at the `k = 2` intermediate fraction
`1708332819770862266156013159371549 / 1559613153740868959131942131582631` and at the Thirty scale.  Thus the unique positive
critical point lies strictly between the `k = 2` and `k = 1` intermediate
fractions, confirming that the next partial quotient is exactly `1` (not
assumed from an approximate expansion).

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale935750639509373564536162584893768

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 935750639509373564536162584893768 / 854288455452140058441794372683043

/-- The `k = 2` intermediate fraction between the Thirty and Twenty-Nine
convergents, used to certify that the next partial quotient is exactly `1`. -/
noncomputable def k2Scale : ℝ := 1708332819770862266156013159371549 / 1559613153740868959131942131582631

/-- The leading coefficient at scale
`a = (935750639509373564536162584893768 / 854288455452140058441794372683043) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  (5205835927471130398515317891506195648240075528180786992823363353118414574000341379636562891549321946913445681185551544030217686369628648343975515642141017384800401451583339363087078253652585550631900995698715197999404636667850980224 / 8301790531680955820513233895648891738146716590659891671281648489400456230205098450359886382789018324479801112129328687464141885521382620848239815384412710086239807614991282905567111378853108700743972504097839941530099573257972002675 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  (1301458981867782599628829472876548912060018882045196748205840838279603643500085344909140722887330486728361420296387886007554421592407162085993878910535254346200100362895834840771769563413146387657975248924678799499851159166962745056 / 8301790531680955820513233895648891738146716590659891671281648489400456230205098450359886382789018324479801112129328687464141885521382620848239815384412710086239807614991282905567111378853108700743972504097839941530099573257972002675 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (2194965049922053015192836277623376369387118109339508805752427095991891772543348694347697240513220249149526895520479860214793355535156350124844352036820903397696991315514606522132865421132936661451061270167493787977474819767099968896 / 8301790531680955820513233895648891738146716590659891671281648489400456230205098450359886382789018324479801112129328687464141885521382620848239815384412710086239807614991282905567111378853108700743972504097839941530099573257972002675 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-920121049856961360220264357770878299811269297762100023775160153979462402596593614270637535446595944274197094548654905645927186489575953134901676093700208516883740010067049544586593194316151872557766186907934620253032882397963913216 / 1660358106336191164102646779129778347629343318131978334256329697880091246041019690071977276557803664895960222425865737492828377104276524169647963076882542017247961522998256581113422275770621740148794500819567988306019914651594400535 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (166874460839873327116231633969502625474721597946030894152857795925393089375272512395618666634411605869728114535427581316417965437787314436681872811714938167738603877203663640117603740012183501820071180768599403642834894304165789696 / 332071621267238232820529355825955669525868663626395666851265939576018249208203938014395455311560732979192044485173147498565675420855304833929592615376508403449592304599651316222684455154124348029758900163913597661203982930318880107 : ℝ)

lemma scale_eq : scale = (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) := rfl

lemma k2Scale_eq : k2Scale = (1708332819770862266156013159371549 / 1559613153740868959131942131582631 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (5205835927471130398515317891506195648240075528180786992823363353118414574000341379636562891549321946913445681185551544030217686369628648343975515642141017384800401451583339363087078253652585550631900995698715197999404636667850980224 / 8301790531680955820513233895648891738146716590659891671281648489400456230205098450359886382789018324479801112129328687464141885521382620848239815384412710086239807614991282905567111378853108700743972504097839941530099573257972002675 : ℝ) := rfl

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
    leadingDerivative (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the previous (Thirty)
continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is also increasing at the `k = 2` intermediate
fraction, so the critical point lies above that fraction. -/
lemma leadingDerivative_k2_pos :
    0 < leadingDerivative k2Scale := by
  rw [leadingDerivative, k2Scale_eq]
  norm_num

/-- The derivative is positive at the previous scale and negative at the new
scale, so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ∧
      leadingDerivative (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The previous (Thirty) scale is strictly smaller than the new scale,
so the two derivative signs bracket the critical point in increasing order. -/
lemma prev_scale_lt_scale :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) := by
  norm_num

/-- The new scale is the `k = 1` intermediate fraction and `k2Scale` is the
`k = 2` intermediate fraction; the critical point is bracketed above `k2Scale`
and `k2Scale` lies strictly between the previous scale and the new scale. -/
lemma prev_lt_k2_lt_new :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < k2Scale ∧
      k2Scale < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) := by
  constructor
  · rw [k2Scale_eq]; norm_num
  · rw [k2Scale_eq]; norm_num

lemma k2_derivative_bracket :
    0 < leadingDerivative k2Scale ∧
      leadingDerivative (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) < 0 :=
  ⟨leadingDerivative_k2_pos, leadingDerivative_new_neg⟩

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the Thirty and Twenty-Nine convergents. -/
lemma scale_recurrence_num :
    (935750639509373564536162584893768 : ℤ) = 1 * 772582180261488701619850574477781 + 163168459247884862916312010415987 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the Thirty and Twenty-Nine convergents. -/
lemma scale_recurrence_den :
    (854288455452140058441794372683043 : ℤ) = 1 * 705324698288728900690147758899588 + 148963757163411157751646613783455 := by
  norm_num

/-- The new and Thirty continued-fraction scales have determinant `+1`. -/
lemma scale_determinant :
    (935750639509373564536162584893768 : ℤ) * 705324698288728900690147758899588 - 772582180261488701619850574477781 * 854288455452140058441794372683043 = 1 := by
  norm_num

/-- The `k = 2` intermediate fraction is the sum of the new and Thirty
convergents. -/
lemma k2_num_eq :
    (1708332819770862266156013159371549 : ℤ) = 935750639509373564536162584893768 + 772582180261488701619850574477781 := by
  norm_num

lemma k2_den_eq :
    (1559613153740868959131942131582631 : ℤ) = 854288455452140058441794372683043 + 705324698288728900690147758899588 := by
  norm_num

/-- Combined exact certificate for the partial quotient `1`: recurrence,
determinant, and strict derivative brackets. -/
theorem partial_quotient_one_certificate :
    (935750639509373564536162584893768 : ℤ) = 1 * 772582180261488701619850574477781 + 163168459247884862916312010415987 ∧
      (854288455452140058441794372683043 : ℤ) = 1 * 705324698288728900690147758899588 + 148963757163411157751646613783455 ∧
      (935750639509373564536162584893768 : ℤ) * 705324698288728900690147758899588 - 772582180261488701619850574477781 * 854288455452140058441794372683043 = 1 ∧
      leadingDerivative (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) < 0 ∧
      0 < leadingDerivative k2Scale ∧
      (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < k2Scale ∧
      k2Scale < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_neg, leadingDerivative_k2_pos,
    prev_lt_k2_lt_new.1, prev_lt_k2_lt_new.2⟩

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
    (hs : (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ^ 2 < s ^ 2
  · have hnewSq : leadingDerivativeSq ((935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hnewSq
  · have heq : s ^ 2 = (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_neg

/-- The leading derivative is positive at every scale with `s²` at most the
previous (Thirty) scale squared. -/
lemma leadingDerivative_pos_of_prev_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2
  · have hprevSq : 0 < leadingDerivativeSq ((772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_prev_pos
    exact hprevSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_prev_pos

/-- Every critical point of the leading polynomial has its square in the bracket
between the previous (Thirty) and new (higher) continued-fraction scales. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2 < s ^ 2 ∧
      s ^ 2 < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_prev_sq_le hle'
    linarith
  · by_contra hle
    have hle' : (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_new_sq_le hle'
    linarith

/-- The leading derivative is positive at every scale with `s²` at most the
`k = 2` intermediate fraction squared. -/
lemma leadingDerivative_pos_of_k2_sq_le {s : ℝ}
    (hs : s ^ 2 ≤ k2Scale ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < k2Scale ^ 2
  · have hk2Sq : 0 < leadingDerivativeSq (k2Scale ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k2_pos
    exact hk2Sq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = k2Scale ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k2_pos

/-- Every critical point of the leading polynomial has its square between the
`k = 2` intermediate fraction and the new `k = 1` intermediate fraction. -/
theorem critical_sq_bracket_k2 {s : ℝ} (hroot : leadingDerivative s = 0) :
    k2Scale ^ 2 < s ^ 2 ∧
      s ^ 2 < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ k2Scale ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_k2_sq_le hle'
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
`772582180261488701619850574477781 / 705324698288728900690147758899588` walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale772582180261488701619850574477781.walkConstant <
      walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale772582180261488701619850574477781.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale772582180261488701619850574477781.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `1`, and the new
scale strictly improves the Thirty walk constant. -/
theorem new_scale_is_next_convergent_improvement :
    (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale772582180261488701619850574477781.walkConstant < walkConstant :=
  ⟨prev_scale_lt_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves the previous
`772582180261488701619850574477781 / 705324698288728900690147758899588` one. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale772582180261488701619850574477781.policyConstant <
      policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale772582180261488701619850574477781.policyConstant_eq,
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
    (5205835927471130398515317891506195648240075528180786992823363353118414574000341379636562891549321946913445681185551544030217686369628648343975515642141017384800401451583339363087078253652585550631900995698715197999404636667850980224 / 8301790531680955820513233895648891738146716590659891671281648489400456230205098450359886382789018324479801112129328687464141885521382620848239815384412710086239807614991282905567111378853108700743972504097839941530099573257972002675 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (1301458981867782599628829472876548912060018882045196748205840838279603643500085344909140722887330486728361420296387886007554421592407162085993878910535254346200100362895834840771769563413146387657975248924678799499851159166962745056 / 8301790531680955820513233895648891738146716590659891671281648489400456230205098450359886382789018324479801112129328687464141885521382620848239815384412710086239807614991282905567111378853108700743972504097839941530099573257972002675 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      (1301458981867782599628829472876548912060018882045196748205840838279603643500085344909140722887330486728361420296387886007554421592407162085993878910535254346200100362895834840771769563413146387657975248924678799499851159166962745056 / 8301790531680955820513233895648891738146716590659891671281648489400456230205098450359886382789018324479801112129328687464141885521382620848239815384412710086239807614991282905567111378853108700743972504097839941530099573257972002675 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale935750639509373564536162584893768
