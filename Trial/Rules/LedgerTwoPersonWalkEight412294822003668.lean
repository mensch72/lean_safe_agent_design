import Trial.Rules.LedgerTwoPersonWalkEight246792926570041

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (412294822003668 / 376402314686209) / sqrt n`.  This is the next
continued-fraction convergent after `246792926570041 / 225308259651926` to the
maximizer of the leading polynomial (partial quotient 1).  Its finite-horizon
correction is a nonnegative quadratic for every `n ≥ 2`, and its leading
coefficient strictly improves the `246792926570041 / 225308259651926` constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale412294822003668

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 412294822003668 / 376402314686209

/-- The exact leading coefficient at scale `a = (412294822003668/376402314686209) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  2397323662075293125996542778607821555095091785304365491961603926510018472885665148715633524404896092404 /
    3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  599330915518823281499135694651955388773772946326091372990400981627504618221416287178908381101224023101 /
    3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (412294822003668 / 376402314686209 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (2397323662075293125996542778607821555095091785304365491961603926510018472885665148715633524404896092404 /
      3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (1010796676060935273535268628792892312215936589096298457467675179380007767266454118606482347931511406808 / 3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-60531734975014913583691754879861864936311754407568466768635324356625457467429964680505949023120781056 / 109229494175776102455983207017026152987286733754070899329044855571503688321586547491541320220364208405 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (537927951243124595280105635132756140768847436485964526906895797633521324541813648340130784441238359296 / 1070449042922605804068635428766856299275409990789894813424639584600736145551548165417104938159569242369 : ℝ) := by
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
    (412294822003668 : ℤ) * 225308259651926 - 246792926570041 * 376402314686209 = -1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (412294822003668 : ℤ) = 1 * 246792926570041 + 165501895433627 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 1)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (376402314686209 : ℤ) = 1 * 225308259651926 + 151094055034283 := by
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

/-- The next convergent strictly improves the `246792926570041/225308259651926` walk constant. -/
theorem scale246792926570041_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale246792926570041.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale246792926570041.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `246792926570041/225308259651926` one. -/
theorem scale246792926570041_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale246792926570041.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale246792926570041.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale246792926570041.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `246792926570041/225308259651926` file. -/
theorem scale246792926570041_walkConstant_lt_explicit_walkConstant :
    (473149582469945863174885768348393140814565477174665611098179776184281637068771445325866267823993138777223 /
    754535636263495602506985167514856383716900154976442173557010793742645071450515004898373925994367768985600 : ℝ) <
      2397323662075293125996542778607821555095091785304365491961603926510018472885665148715633524404896092404 /
        3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale246792926570041_policyConstant_lt_explicit_policyConstant :
    (473149582469945863174885768348393140814565477174665611098179776184281637068771445325866267823993138777223 /
      3018142545053982410027940670059425534867600619905768694228043174970580285802060019593495703977471075942400 : ℝ) <
      599330915518823281499135694651955388773772946326091372990400981627504618221416287178908381101224023101 /
        3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175 := by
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
    (2397323662075293125996542778607821555095091785304365491961603926510018472885665148715633524404896092404 /
      3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (599330915518823281499135694651955388773772946326091372990400981627504618221416287178908381101224023101 /
          3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      599330915518823281499135694651955388773772946326091372990400981627504618221416287178908381101224023101 /
        3823032296152163585959412245595915354555035681392481476516569945002629091255529162203946207712747294175 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale412294822003668
