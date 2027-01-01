import Trial.Rules.LedgerTwoPersonWalkEight6593797318897889

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (154212398297809869 / 140787370043882878) / sqrt n`.  This is the next
continued-fraction convergent after `6593797318897889 / 6019771389180347` to
the maximizer of the leading polynomial (partial quotient 23).  Its
finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`, and its
leading coefficient strictly improves the `6593797318897889 / 6019771389180347`
constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale154212398297809869

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 154212398297809869 / 140787370043882878

/-- The exact leading coefficient at scale
`a = (154212398297809869 / 140787370043882878) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219 / 28066343681485692213283720721759152396369288903122546463370319620076725755076199886184696520032352665842341501773691220787200

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219 / 112265374725942768853134882887036609585477155612490185853481278480306903020304799544738786080129410663369366007094764883148800

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (154212398297809869 / 140787370043882878 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219 / 28066343681485692213283720721759152396369288903122546463370319620076725755076199886184696520032352665842341501773691220787200 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (1855161342148678695774610629839410815748181452326977743559401293718852612710572504028255392091239473717704169965612689188797 / 7016585920371423053320930180439788099092322225780636615842579905019181438769049971546174130008088166460585375443422805196800 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-777676620341863434420763646579045315784438262416935037070121837710621692964692739270212005114033016197038758630297271179003 / 1403317184074284610664186036087957619818464445156127323168515981003836287753809994309234826001617633292117075088684561039360 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (35260134182208301040182114545443221139533796114669313514758283575957455283189760171359737114468323873649595456445356276213 / 70165859203714230533209301804397880990923222257806366158425799050191814387690499715461741300080881664605853754434228051968 : ℝ) := by
  rw [correctionC, scale_eq]
  norm_num

/-- The registered walk constant is exactly the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (154212398297809869 : ℤ) * 6019771389180347 - 6593797318897889 * 140787370043882878 = 1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 23)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (154212398297809869 : ℤ) = 23 * 6593797318897889 + 2555059963158422 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 23)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (140787370043882878 : ℤ) = 23 * 6019771389180347 + 2332628092734897 := by
  norm_num

/-- The finite-horizon correction is nonnegative.  In terms of `n - 2`, its
numerator is `A * (n-2)² + (4*A+B) * (n-2) + (4*A+2*B+C)`, and all three
coefficients are nonnegative. -/
lemma correction_numerator_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ correctionA * (n : ℝ) ^ 2 + correctionB * (n : ℝ) + correctionC := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn20 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hn2
  have hA : 0 ≤ correctionA := by
    rw [correctionA_eq]
    norm_num
  have hlin : 0 ≤ 4 * correctionA + correctionB := by
    rw [correctionA_eq, correctionB_eq]
    norm_num
  have hconst : 0 ≤ 4 * correctionA + 2 * correctionB + correctionC := by
    rw [correctionA_eq, correctionB_eq, correctionC_eq]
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

/-- The next convergent strictly improves the `6593797318897889/6019771389180347` walk constant. -/
theorem scale6593797318897889_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale6593797318897889.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale6593797318897889.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `6593797318897889/6019771389180347` one. -/
theorem scale6593797318897889_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale6593797318897889.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale6593797318897889.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale6593797318897889.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `6593797318897889/6019771389180347` file. -/
theorem scale6593797318897889_walkConstant_lt_explicit_walkConstant :
    (4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 7333308491665664392800388786151331778520305005059697817577911533694163919880411017008554785959762063839771682892800 : ℝ) <
      17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219 / 28066343681485692213283720721759152396369288903122546463370319620076725755076199886184696520032352665842341501773691220787200 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale6593797318897889_policyConstant_lt_explicit_policyConstant :
    (4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 29333233966662657571201555144605327114081220020238791270311646134776655679521644068034219143839048255359086731571200 : ℝ) <
      17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219 / 112265374725942768853134882887036609585477155612490185853481278480306903020304799544738786080129410663369366007094764883148800 := by
  norm_num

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
    (17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219 / 28066343681485692213283720721759152396369288903122546463370319620076725755076199886184696520032352665842341501773691220787200 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219 / 112265374725942768853134882887036609585477155612490185853481278480306903020304799544738786080129410663369366007094764883148800 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      17599670785748710031290292462420377279320090160678883339572610117969094097298301061672593614943796555603992545062081597242219 / 112265374725942768853134882887036609585477155612490185853481278480306903020304799544738786080129410663369366007094764883148800 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale154212398297809869
