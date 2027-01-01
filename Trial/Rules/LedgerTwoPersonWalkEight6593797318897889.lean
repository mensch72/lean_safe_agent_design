import Trial.Rules.LedgerTwoPersonWalkEight2555059963158422

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (6593797318897889 / 6019771389180347) / sqrt n`.  This is the next
continued-fraction convergent after `2555059963158422 / 2332628092734897` to
the maximizer of the leading polynomial (partial quotient 2).  Its
finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`, and its
leading coefficient strictly improves the `2555059963158422 / 2332628092734897`
constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale6593797318897889

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 6593797318897889 / 6019771389180347

/-- The exact leading coefficient at scale
`a = (6593797318897889 / 6019771389180347) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 7333308491665664392800388786151331778520305005059697817577911533694163919880411017008554785959762063839771682892800

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 29333233966662657571201555144605327114081220020238791270311646134776655679521644068034219143839048255359086731571200

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (6593797318897889 / 6019771389180347 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 7333308491665664392800388786151331778520305005059697817577911533694163919880411017008554785959762063839771682892800 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (484725426944840423194387963154457791522883308475440073692886608239355017499062767216350033862983790745796011180127 / 1833327122916416098200097196537832944630076251264924454394477883423540979970102754252138696489940515959942920723200 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-203195066248862978149476120858287479349039516170466581368791437300483540604591955974643871382906467880451838197903 / 366665424583283219640019439307566588926015250252984890878895576684708195994020550850427739297988103191988584144640 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (9212936474736822683171728517736317126427800987873245831193586148859334622153583328878036616808363009564702854193 / 18333271229164160982000971965378329446300762512649244543944778834235409799701027542521386964899405159599429207232 : ℝ) := by
  rw [correctionC, scale_eq]
  norm_num

/-- The registered walk constant is exactly the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The two consecutive continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (6593797318897889 : ℤ) * 2332628092734897 - 2555059963158422 * 6019771389180347 = -1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 2)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (6593797318897889 : ℤ) = 2 * 2555059963158422 + 1483677392581045 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 2)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (6019771389180347 : ℤ) = 2 * 2332628092734897 + 1354515203710553 := by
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

/-- The next convergent strictly improves the `2555059963158422/2332628092734897` walk constant. -/
theorem scale2555059963158422_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2555059963158422.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale2555059963158422.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `2555059963158422/2332628092734897` one. -/
theorem scale2555059963158422_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2555059963158422.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale2555059963158422.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2555059963158422.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `2555059963158422/2332628092734897` file. -/
theorem scale2555059963158422_walkConstant_lt_explicit_walkConstant :
    (1963613326837873724622735050356963639197623094461110146002359062830356008557201493466248431368735096511675747 / 3131390760627387096372613611608485665998099357192949582461457262591452323953177554181860864684235843801354275 : ℝ) <
      4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 7333308491665664392800388786151331778520305005059697817577911533694163919880411017008554785959762063839771682892800 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale2555059963158422_policyConstant_lt_explicit_policyConstant :
    (1963613326837873724622735050356963639197623094461110146002359062830356008557201493466248431368735096511675747 / 12525563042509548385490454446433942663992397428771798329845829050365809295812710216727443458736943375205417100 : ℝ) <
      4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 29333233966662657571201555144605327114081220020238791270311646134776655679521644068034219143839048255359086731571200 := by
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
    (4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 7333308491665664392800388786151331778520305005059697817577911533694163919880411017008554785959762063839771682892800 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 29333233966662657571201555144605327114081220020238791270311646134776655679521644068034219143839048255359086731571200 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      4598526145348589159195891797183040900662730455204174987529072547615038948083421070144373243193741270211743511635619 / 29333233966662657571201555144605327114081220020238791270311646134776655679521644068034219143839048255359086731571200 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale6593797318897889
