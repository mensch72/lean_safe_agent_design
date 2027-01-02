import Trial.Rules.RoughCapFourLedgerWalkThirtyOne935750639509373564536162584893768

/-!
# Scale Thirty-Two for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (2644083459280235830692175744265317 / 2413901609193009017573736504265674) / sqrt n`.

This convergent has partial quotient `2` from the Thirty-One and Thirty
convergents: `p = 2 * p(Thirty-One) + p(Thirty)` and similarly for `q`.
Its determinant with Thirty-One is `-1`.  The derivative of the leading
polynomial is positive at the new (lower) scale and negative at the `k = 3`
intermediate fraction `3579834098789609395228338329159085 / 3268190064645149076015530876948717`; it is also negative at Thirty-One.
Thus the unique positive critical point lies strictly between the new scale
and the `k = 3` intermediate fraction, confirming that the next partial
quotient is exactly `2` (not assumed from an approximate expansion).

The finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and the leading coefficient strictly improves the Thirty-One walk constant.
This is an explicit rational no-lot two-person lower bound, not a claim about
the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale2644083459280235830692175744265317

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction scale for the explicit walk lower bound. -/
noncomputable def scale : ℝ := 2644083459280235830692175744265317 / 2413901609193009017573736504265674

/-- The `k = 3` intermediate fraction between the new and Thirty-One
convergents, used to certify that the next partial quotient is exactly `2`. -/
noncomputable def k3Scale : ℝ := 3579834098789609395228338329159085 / 3268190064645149076015530876948717

/-- The leading coefficient at scale `a = (2644083459280235830692175744265317 / 2413901609193009017573736504265674) / sqrt n`. -/
noncomputable def walkConstant : ℝ := (2555491056844731529843035279155369298129179978827205493469644019662712845703780009096845907644914724945765628816375754894411399500747051035606928337632875721427531217083876058616601814471469533268521561295043056612945815260445410493174721 / 4075263176766072346596141494884047833062976304742912167331992163139028891873721215373481294470597316108460612531134328296724778528738465177575150016856467710414737887095820277542958428238167503309887068717185622381477631859746585021644800 : ℝ)

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := (2555491056844731529843035279155369298129179978827205493469644019662712845703780009096845907644914724945765628816375754894411399500747051035606928337632875721427531217083876058616601814471469533268521561295043056612945815260445410493174721 / 16301052707064289386384565979536191332251905218971648669327968652556115567494884861493925177882389264433842450124537313186899114114953860710300600067425870841658951548383281110171833712952670013239548274868742489525910527438986340086579200 : ℝ)

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ := (269371414759866283916691148613533010045927860073939536228070016007581151402908257820068418678257686864272974907383215623798750512541298475276808719958818388017443758135372438515336795944315963615402636745248321487208253148717051362704503 / 1018815794191518086649035373721011958265744076185728041832998040784757222968430303843370323617649329027115153132783582074181194632184616294393787504214116927603684471773955069385739607059541875827471767179296405595369407964936646255411200 : ℝ)

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ := (-112919478585367395775142832331205824315341429935707780241917596416435971721703829179714598512631220160343721102915533023343949753656594209285778461443747095186276075600247522055679257785718210791534633607696650526971576424811343425025777 / 203763158838303617329807074744202391653148815237145608366599608156951444593686060768674064723529865805423030626556716414836238926436923258878757500842823385520736894354791013877147921411908375165494353435859281119073881592987329251082240 : ℝ)

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (15359427797719220036820358359269652576471603242918739784807652770587555482363971539042830909839981934382846139909918059852417235864550754184633066226620937809400933285728033676858536940183046915860172573514881050876317134749114045795741 / 30564473825745542599471061211630358747972322285571841254989941223542716689052909115301109708529479870813454593983507462225435838965538488831813625126423507828110534153218652081572188211786256274824153015378892167861082238948099387662336 : ℝ)

lemma scale_eq : scale = (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) := rfl

lemma k3Scale_eq : k3Scale = (3579834098789609395228338329159085 / 3268190064645149076015530876948717 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (2555491056844731529843035279155369298129179978827205493469644019662712845703780009096845907644914724945765628816375754894411399500747051035606928337632875721427531217083876058616601814471469533268521561295043056612945815260445410493174721 / 4075263176766072346596141494884047833062976304742912167331992163139028891873721215373481294470597316108460612531134328296724778528738465177575150016856467710414737887095820277542958428238167503309887068717185622381477631859746585021644800 : ℝ) := rfl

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

/-- The leading polynomial is increasing at the new (lower) scale. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the previous Thirty-One scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the `k = 3` intermediate
fraction, so the critical point lies below that fraction. -/
lemma leadingDerivative_k3_neg :
    leadingDerivative k3Scale < 0 := by
  rw [leadingDerivative, k3Scale_eq]
  norm_num

/-- The derivative signs bracket a critical point between the new scale and
the `k = 3` intermediate fraction. -/
lemma scale_bracket :
    0 < leadingDerivative (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ∧ leadingDerivative k3Scale < 0 :=
  ⟨leadingDerivative_new_pos, leadingDerivative_k3_neg⟩

/-- The new scale is strictly below Thirty-One, although its walk constant
is strictly larger. -/
lemma scale_lt_prev_scale : (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) := by
  norm_num

/-- Thirty is strictly below the new scale. -/
lemma thirty_scale_lt_scale : (772582180261488701619850574477781 / 705324698288728900690147758899588 : ℝ) < (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) := by
  norm_num

/-- The new scale and `k3Scale` lie strictly between Thirty and Thirty-One,
with the new scale below `k3Scale`. -/
lemma new_lt_k3_lt_prev :
    (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) < k3Scale ∧ k3Scale < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) := by
  constructor
  · rw [k3Scale_eq]; norm_num
  · rw [k3Scale_eq]; norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 2)
from Thirty-One and Thirty. -/
lemma scale_recurrence_num :
    (2644083459280235830692175744265317 : ℤ) = 2 * 935750639509373564536162584893768 + 772582180261488701619850574477781 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 2)
from Thirty-One and Thirty. -/
lemma scale_recurrence_den :
    (2413901609193009017573736504265674 : ℤ) = 2 * 854288455452140058441794372683043 + 705324698288728900690147758899588 := by
  norm_num

/-- The new and Thirty-One continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (2644083459280235830692175744265317 : ℤ) * 854288455452140058441794372683043 - 935750639509373564536162584893768 * 2413901609193009017573736504265674 = -1 := by
  norm_num

/-- The `k = 3` intermediate fraction is the sum of the new and Thirty-One
convergents. -/
lemma k3_num_eq :
    (3579834098789609395228338329159085 : ℤ) = 2644083459280235830692175744265317 + 935750639509373564536162584893768 := by
  norm_num

lemma k3_den_eq :
    (3268190064645149076015530876948717 : ℤ) = 2413901609193009017573736504265674 + 854288455452140058441794372683043 := by
  norm_num

/-- Combined exact certificate for partial quotient `2`: recurrence,
determinant, derivative signs, and strict scale brackets. -/
theorem partial_quotient_two_certificate :
    (2644083459280235830692175744265317 : ℤ) = 2 * 935750639509373564536162584893768 + 772582180261488701619850574477781 ∧
      (2413901609193009017573736504265674 : ℤ) = 2 * 854288455452140058441794372683043 + 705324698288728900690147758899588 ∧
      (2644083459280235830692175744265317 : ℤ) * 854288455452140058441794372683043 - 935750639509373564536162584893768 * 2413901609193009017573736504265674 = -1 ∧
      0 < leadingDerivative (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ∧
      leadingDerivative k3Scale < 0 ∧
      leadingDerivative (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) < 0 ∧
      (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) < k3Scale ∧ k3Scale < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) :=
  ⟨scale_recurrence_num, scale_recurrence_den, scale_determinant,
    leadingDerivative_new_pos, leadingDerivative_k3_neg,
    leadingDerivative_prev_neg, new_lt_k3_lt_prev.1, new_lt_k3_lt_prev.2⟩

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
    (hs : s ^ 2 ≤ (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2) :
    0 < leadingDerivative s := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : s ^ 2 < (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2
  · have hnewSq : 0 < leadingDerivativeSq ((2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2) := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_new_pos
    exact hnewSq.trans (leadingDerivativeSq_strictAnti hlt)
  · have heq : s ^ 2 = (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2 :=
      le_antisymm hs (le_of_not_gt hlt)
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_new_pos

/-- The leading derivative is negative at every scale with `s²` at least the
`k = 3` intermediate fraction squared. -/
lemma leadingDerivative_neg_of_k3_sq_le {s : ℝ}
    (hs : k3Scale ^ 2 ≤ s ^ 2) :
    leadingDerivative s < 0 := by
  rw [leadingDerivative_eq_sq]
  by_cases hlt : k3Scale ^ 2 < s ^ 2
  · have hk3Sq : leadingDerivativeSq (k3Scale ^ 2) < 0 := by
      rw [← leadingDerivative_eq_sq]
      exact leadingDerivative_k3_neg
    exact (leadingDerivativeSq_strictAnti hlt).trans hk3Sq
  · have heq : s ^ 2 = k3Scale ^ 2 :=
      le_antisymm (le_of_not_gt hlt) hs
    rw [heq, ← leadingDerivative_eq_sq]
    exact leadingDerivative_k3_neg

/-- Every critical point of the leading polynomial has its square strictly
between the new scale squared and the `k = 3` intermediate fraction squared. -/
theorem critical_sq_bracket {s : ℝ} (hroot : leadingDerivative s = 0) :
    (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2 < s ^ 2 ∧ s ^ 2 < k3Scale ^ 2 := by
  constructor
  · by_contra hle
    have hle' : s ^ 2 ≤ (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) ^ 2 := le_of_not_gt hle
    have hpos := leadingDerivative_pos_of_new_sq_le hle'
    linarith
  · by_contra hle
    have hle' : k3Scale ^ 2 ≤ s ^ 2 := le_of_not_gt hle
    have hneg := leadingDerivative_neg_of_k3_sq_le hle'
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

/-- The new convergent strictly improves the Thirty-One walk constant. -/
theorem prev_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale935750639509373564536162584893768.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale935750639509373564536162584893768.walkConstant_eq_leadingPolynomial,
      walkConstant_eq_leadingPolynomial,
      SafeAgents.Rough.Cap4.LedgerWalk.Scale935750639509373564536162584893768.scale_eq,
      scale_eq]
  norm_num

/-- The next continued-fraction step has partial quotient `2`; its scale is
below Thirty-One and its walk constant is strictly larger. -/
theorem new_scale_is_next_convergent_improvement :
    (2644083459280235830692175744265317 / 2413901609193009017573736504265674 : ℝ) < (935750639509373564536162584893768 / 854288455452140058441794372683043 : ℝ) ∧
      SafeAgents.Rough.Cap4.LedgerWalk.Scale935750639509373564536162584893768.walkConstant < walkConstant :=
  ⟨scale_lt_prev_scale, prev_walkConstant_lt_walkConstant⟩

/-- The induced policy constant strictly improves Thirty-One. -/
theorem prev_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale935750639509373564536162584893768.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale935750639509373564536162584893768.policyConstant_eq, policyConstant_eq]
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
    (2555491056844731529843035279155369298129179978827205493469644019662712845703780009096845907644914724945765628816375754894411399500747051035606928337632875721427531217083876058616601814471469533268521561295043056612945815260445410493174721 / 4075263176766072346596141494884047833062976304742912167331992163139028891873721215373481294470597316108460612531134328296724778528738465177575150016856467710414737887095820277542958428238167503309887068717185622381477631859746585021644800 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (2555491056844731529843035279155369298129179978827205493469644019662712845703780009096845907644914724945765628816375754894411399500747051035606928337632875721427531217083876058616601814471469533268521561295043056612945815260445410493174721 / 16301052707064289386384565979536191332251905218971648669327968652556115567494884861493925177882389264433842450124537313186899114114953860710300600067425870841658951548383281110171833712952670013239548274868742489525910527438986340086579200 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < (2555491056844731529843035279155369298129179978827205493469644019662712845703780009096845907644914724945765628816375754894411399500747051035606928337632875721427531217083876058616601814471469533268521561295043056612945815260445410493174721 / 16301052707064289386384565979536191332251905218971648669327968652556115567494884861493925177882389264433842450124537313186899114114953860710300600067425870841658951548383281110171833712952670013239548274868742489525910527438986340086579200 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale2644083459280235830692175744265317
