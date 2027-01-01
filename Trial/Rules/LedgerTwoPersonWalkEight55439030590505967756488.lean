import Trial.Rules.LedgerTwoPersonWalkEight28095373402317762671013

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (55439030590505967756488 / 50612761365313355373995) / sqrt n`.  This is the next
continued-fraction convergent after
`28095373402317762671013 / 25649518296670906254047` to the maximizer of the leading
polynomial (partial quotient 1).  Its finite-horizon correction is a nonnegative
quadratic for every `n ≥ 2`, and its leading coefficient strictly improves the
`28095373402317762671013 / 25649518296670906254047` constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale55439030590505967756488

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 55439030590505967756488 / 50612761365313355373995

/-- The exact leading coefficient at scale
`a = (55439030590505967756488 / 50612761365313355373995) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  106701107747953217163784139986610595725841268800157157597296675908382659478120317259366776159883261267826224278733784815701094257721750394339336110051837959552 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  26675276936988304290946034996652648931460317200039289399324168977095664869530079314841694039970815316956556069683446203925273564430437598584834027512959489888 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (55439030590505967756488 / 50612761365313355373995 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (106701107747953217163784139986610595725841268800157157597296675908382659478120317259366776159883261267826224278733784815701094257721750394339336110051837959552 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (44988971138876390328383873296785691550773448937080735706843314285864904031503058059165484716252108419616629019259090104846910211734333614791890944068803507072 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-471480165000320815389453617939368906799971969105484623269136466046342343066258466948897739652677250608896076199516426972850153527214504466948833715502172596224 / 850785789605294722954381280092764685573971872359186262934256651535244840723729832504867234833508508393394699949173865892783952752167898532115495806381531171875 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (427541562837596441590606502603138478577723086314565253545517923158673792443991462110494952276378620722571832361370571513401297084466326607418505209387838898176 / 850785789605294722954381280092764685573971872359186262934256651535244840723729832504867234833508508393394699949173865892783952752167898532115495806381531171875 : ℝ) := by
  rw [correctionC, scale_eq]
  norm_num

/-- The registered walk constant is exactly the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The derivative of the leading polynomial. -/
noncomputable def leadingDerivative (s : ℝ) : ℝ :=
  (24 / 25 : ℝ) - (333 / 200 : ℝ) * s ^ 2 + (405 / 256 : ℝ) * s ^ 4 -
    (735 / 1024 : ℝ) * s ^ 6

/-- The leading polynomial is increasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_pos :
    0 < leadingDerivative (28095373402317762671013 / 25649518296670906254047 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is decreasing at the new continued-fraction scale, so
the two scales bracket a critical point of the leading polynomial. -/
lemma leadingDerivative_new_neg :
    leadingDerivative (55439030590505967756488 / 50612761365313355373995 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from positive to negative across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    0 < leadingDerivative (28095373402317762671013 / 25649518296670906254047 : ℝ) ∧
      leadingDerivative (55439030590505967756488 / 50612761365313355373995 : ℝ) < 0 :=
  ⟨leadingDerivative_prev_pos, leadingDerivative_new_neg⟩

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (55439030590505967756488 : ℤ) * 25649518296670906254047 -
      28095373402317762671013 * 50612761365313355373995 = 1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (55439030590505967756488 : ℤ) = 1 * 28095373402317762671013 + 27343657188188205085475 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (50612761365313355373995 : ℤ) = 1 * 25649518296670906254047 + 24963243068642449119948 := by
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

/-- The next convergent strictly improves the `28095373402317762671013/25649518296670906254047` walk constant. -/
theorem scale28095373402317762671013_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale28095373402317762671013.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale28095373402317762671013.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `28095373402317762671013/25649518296670906254047` one. -/
theorem scale28095373402317762671013_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale28095373402317762671013.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale28095373402317762671013.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale28095373402317762671013.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `28095373402317762671013/25649518296670906254047` file. -/
theorem scale28095373402317762671013_walkConstant_lt_explicit_walkConstant :
    (117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 186979700151780291401992838513686826860339825574275263687664630725864874200165456516772971761556047593315097448242893862268397784581793482083861027272910911052800 : ℝ) <
      106701107747953217163784139986610595725841268800157157597296675908382659478120317259366776159883261267826224278733784815701094257721750394339336110051837959552 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale28095373402317762671013_policyConstant_lt_explicit_policyConstant :
    (117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 747918800607121165607971354054747307441359302297101054750658522903459496800661826067091887046224190373260389792971575449073591138327173928335444109091643644211200 : ℝ) <
      26675276936988304290946034996652648931460317200039289399324168977095664869530079314841694039970815316956556069683446203925273564430437598584834027512959489888 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375 := by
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
    (106701107747953217163784139986610595725841268800157157597296675908382659478120317259366776159883261267826224278733784815701094257721750394339336110051837959552 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (26675276936988304290946034996652648931460317200039289399324168977095664869530079314841694039970815316956556069683446203925273564430437598584834027512959489888 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      26675276936988304290946034996652648931460317200039289399324168977095664869530079314841694039970815316956556069683446203925273564430437598584834027512959489888 / 170157157921058944590876256018552937114794374471837252586851330307048968144745966500973446966701701678678939989834773178556790550433579706423099161276306234375 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale55439030590505967756488
