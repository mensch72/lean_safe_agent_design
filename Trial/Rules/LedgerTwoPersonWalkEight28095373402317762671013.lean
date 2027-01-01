import Trial.Rules.LedgerTwoPersonWalkEight27343657188188205085475

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (28095373402317762671013 / 25649518296670906254047) / sqrt n`.  This is the next
continued-fraction convergent after
`27343657188188205085475 / 24963243068642449119948` to the maximizer of the leading
polynomial (partial quotient 1).  Its finite-horizon correction is a nonnegative
quadratic for every `n ≥ 2`, and its leading coefficient strictly improves the
`27343657188188205085475 / 24963243068642449119948` constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale28095373402317762671013

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 28095373402317762671013 / 25649518296670906254047

/-- The exact leading coefficient at scale
`a = (28095373402317762671013 / 25649518296670906254047) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 186979700151780291401992838513686826860339825574275263687664630725864874200165456516772971761556047593315097448242893862268397784581793482083861027272910911052800

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 747918800607121165607971354054747307441359302297101054750658522903459496800661826067091887046224190373260389792971575449073591138327173928335444109091643644211200

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (28095373402317762671013 / 25649518296670906254047 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 186979700151780291401992838513686826860339825574275263687664630725864874200165456516772971761556047593315097448242893862268397784581793482083861027272910911052800 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (12359198455798723481360797112840077352062682623370307651929026813364841429250389920460324948247989537064666881092053084402400497291496468521563370859434917060051 / 46744925037945072850498209628421706715084956393568815921916157681466218550041364129193242940389011898328774362060723465567099446145448370520965256818227727763200 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-5180929263062250087762899279950247919486433528724275716597895352465686254777597443806246321378033675417363071828447942618628662339766530354283592978241910144611 / 9348985007589014570099641925684341343016991278713763184383231536293243710008272825838648588077802379665754872412144693113419889229089674104193051363645545552640 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (234905172954536061632566177171376788722460899624703968766794145823842321151753341253754304371031264484664489484104632812423048860059855908844690559345281565789 / 467449250379450728504982096284217067150849563935688159219161576814662185500413641291932429403890118983287743620607234655670994461454483705209652568182277277632 : ℝ) := by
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

/-- The leading polynomial is decreasing at the previous continued-fraction scale. -/
lemma leadingDerivative_prev_neg :
    leadingDerivative (27343657188188205085475 / 24963243068642449119948 : ℝ) < 0 := by
  rw [leadingDerivative]
  norm_num

/-- The leading polynomial is increasing at the new continued-fraction scale, so
the two scales bracket a critical point of the leading polynomial. -/
lemma leadingDerivative_new_pos :
    0 < leadingDerivative (28095373402317762671013 / 25649518296670906254047 : ℝ) := by
  rw [leadingDerivative]
  norm_num

/-- The derivative changes sign from negative to positive across the two scales,
so they bracket a critical point of the leading polynomial. -/
lemma scale_bracket :
    leadingDerivative (27343657188188205085475 / 24963243068642449119948 : ℝ) < 0 ∧
      0 < leadingDerivative (28095373402317762671013 / 25649518296670906254047 : ℝ) :=
  ⟨leadingDerivative_prev_neg, leadingDerivative_new_pos⟩

/-- The two consecutive continued-fraction scales have determinant `-1`. -/
lemma scale_determinant :
    (28095373402317762671013 : ℤ) * 24963243068642449119948 -
      27343657188188205085475 * 25649518296670906254047 = -1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (28095373402317762671013 : ℤ) = 1 * 27343657188188205085475 + 751716214129557585538 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (25649518296670906254047 : ℤ) = 1 * 24963243068642449119948 + 686275228028457134099 := by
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

/-- The next convergent strictly improves the `27343657188188205085475/24963243068642449119948` walk constant. -/
theorem scale27343657188188205085475_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale27343657188188205085475.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale27343657188188205085475.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `27343657188188205085475/24963243068642449119948` one. -/
theorem scale27343657188188205085475_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale27343657188188205085475.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale27343657188188205085475.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale27343657188188205085475.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `27343657188188205085475/24963243068642449119948` file. -/
theorem scale27343657188188205085475_walkConstant_lt_explicit_walkConstant :
    (184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 294569447667073666003376077905636354903277101039405894349729925351558339141797436904691069313187380987478978977252631863683430829771056888421406255650038611968 : ℝ) <
      117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 186979700151780291401992838513686826860339825574275263687664630725864874200165456516772971761556047593315097448242893862268397784581793482083861027272910911052800 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale27343657188188205085475_policyConstant_lt_explicit_policyConstant :
    (184716803917007318180901392936256992909914820357031187776969916618824465347222230093049198972063769267580570417628618448604093798985570086401567578061627070121 / 1178277790668294664013504311622545419613108404157623577398919701406233356567189747618764277252749523949915915909010527454733723319084227553685625022600154447872 : ℝ) <
      117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 747918800607121165607971354054747307441359302297101054750658522903459496800661826067091887046224190373260389792971575449073591138327173928335444109091643644211200 := by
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
    (117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 186979700151780291401992838513686826860339825574275263687664630725864874200165456516772971761556047593315097448242893862268397784581793482083861027272910911052800 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 747918800607121165607971354054747307441359302297101054750658522903459496800661826067091887046224190373260389792971575449073591138327173928335444109091643644211200 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      117250084429777199251967193405175355760720897721180183680731537418329431987806104823106498692833483469731735962437478167151671458591570044360108858039706462610471 / 747918800607121165607971354054747307441359302297101054750658522903459496800661826067091887046224190373260389792971575449073591138327173928335444109091643644211200 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale28095373402317762671013
