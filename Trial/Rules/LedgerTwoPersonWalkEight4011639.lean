import Trial.Rules.LedgerTwoPersonWalkEight1946702

/-!
# A closer continued-fraction scale for the eighth-moment two-person walk bound

The eighth-moment minorant is evaluated at
`a = (4011639 / 3662404) / sqrt n`.  This is a closer rational
continued-fraction convergent after `1946702 / 1777231` (the intermediate
convergent `2064937 / 1885173` is skipped here) to the maximizer of
the leading polynomial
`24/25 a - 111/200 a^3 + 81/256 a^5 - 105/1024 a^7`.
Its finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`,
and its leading coefficient strictly improves the audited `1946702/1777231`
constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale4011639

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- A continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 4011639 / 3662404

/-- The exact leading coefficient at scale `a = (4011639/3662404) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  141880404522084842179170179120799841648175984587257 /
    226257879676335570657835564141472008411734763110400

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  141880404522084842179170179120799841648175984587257 /
    905031518705342282631342256565888033646939052441600

lemma scale_eq : scale = (4011639 / 3662404 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (141880404522084842179170179120799841648175984587257 /
      226257879676335570657835564141472008411734763110400 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

/-- The registered walk constant is exactly the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The finite-horizon correction is nonnegative. In terms of `n - 2`, its
numerator is a sum of three nonnegative terms. -/
lemma correction_numerator_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (14955452569650140384364811337076240540428900810727 /
        56564469919083892664458891035368002102933690777600 : ℝ) * (n : ℝ) ^ 2 -
      (6269269171260979544198113151268828109529528605977 /
        11312893983816778532891778207073600420586738155520 : ℝ) * (n : ℝ) +
      284250890949870478671906701384898491914996877943 /
        565644699190838926644588910353680021029336907776 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn20 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hn2
  have hquad : 0 ≤
      (14955452569650140384364811337076240540428900810727 /
        56564469919083892664458891035368002102933690777600 : ℝ) *
        ((n : ℝ) - 2) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hlin : 0 ≤
      (28475464422295663816468679591960821614067960213023 /
        56564469919083892664458891035368002102933690777600 : ℝ) *
        ((n : ℝ) - 2) :=
    mul_nonneg (by norm_num) hn20
  have hconst : 0 ≤
      (12777103830488906981334391987053265128960002488719 /
        28282234959541946332229445517684001051466845388800 : ℝ) := by
    norm_num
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
  have h := momentPoly_le_walk (a := (4011639 / 3662404 : ℝ) / r) (by positivity) n 0
  have heq : momentPoly ((4011639 / 3662404 : ℝ) / r) n 0 =
      (141880404522084842179170179120799841648175984587257 /
        226257879676335570657835564141472008411734763110400 : ℝ) * r +
        (14955452569650140384364811337076240540428900810727 /
          56564469919083892664458891035368002102933690777600 : ℝ) / r -
        (6269269171260979544198113151268828109529528605977 /
          11312893983816778532891778207073600420586738155520 : ℝ) / r ^ 3 +
        (284250890949870478671906701384898491914996877943 /
          565644699190838926644588910353680021029336907776 : ℝ) / r ^ 5 := by
    simp only [momentPoly, moment_one, moment_two, moment_three, moment_four]
    norm_num
    rw [← hr2]
    field_simp [hr.ne']
    ring
  rw [heq] at h
  have hP := correction_numerator_nonneg hn
  have hfrac : 0 ≤
      ((14955452569650140384364811337076240540428900810727 /
          56564469919083892664458891035368002102933690777600 : ℝ) *
        (n : ℝ) ^ 2 -
        (6269269171260979544198113151268828109529528605977 /
          11312893983816778532891778207073600420586738155520 : ℝ) * (n : ℝ) +
        284250890949870478671906701384898491914996877943 /
          565644699190838926644588910353680021029336907776) / r ^ 5 :=
    div_nonneg hP (by positivity)
  have hid :
      (141880404522084842179170179120799841648175984587257 /
        226257879676335570657835564141472008411734763110400 : ℝ) * r +
        (14955452569650140384364811337076240540428900810727 /
          56564469919083892664458891035368002102933690777600 : ℝ) / r -
        (6269269171260979544198113151268828109529528605977 /
          11312893983816778532891778207073600420586738155520 : ℝ) / r ^ 3 +
        (284250890949870478671906701384898491914996877943 /
          565644699190838926644588910353680021029336907776 : ℝ) / r ^ 5 -
        walkConstant * r =
      ((14955452569650140384364811337076240540428900810727 /
          56564469919083892664458891035368002102933690777600 : ℝ) * (n : ℝ) ^ 2 -
        (6269269171260979544198113151268828109529528605977 /
          11312893983816778532891778207073600420586738155520 : ℝ) * (n : ℝ) +
        284250890949870478671906701384898491914996877943 /
          565644699190838926644588910353680021029336907776) / r ^ 5 := by
    rw [walkConstant_eq, ← hr2]
    field_simp [hr.ne']
    ring
  have hdiff : 0 ≤
      (141880404522084842179170179120799841648175984587257 /
        226257879676335570657835564141472008411734763110400 : ℝ) * r +
        (14955452569650140384364811337076240540428900810727 /
          56564469919083892664458891035368002102933690777600 : ℝ) / r -
        (6269269171260979544198113151268828109529528605977 /
          11312893983816778532891778207073600420586738155520 : ℝ) / r ^ 3 +
        (284250890949870478671906701384898491914996877943 /
          565644699190838926644588910353680021029336907776 : ℝ) / r ^ 5 -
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
    simp [walk, walkConstant_eq]
  by_cases h1 : n = 1
  · subst n
    norm_num [walk, walkConstant_eq]
  exact walkConstant_mul_sqrt_le_walk_of_two_le (by omega)

/-- The closer convergent strictly improves the `1946702/1777231` walk constant. -/
theorem scale1946702_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1946702.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1946702.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `1946702/1777231` one. -/
theorem scale1946702_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale1946702.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale1946702.policyConstant_eq, policyConstant_eq]
  linarith [scale1946702_walkConstant_lt_walkConstant]

/-- The literal walk constants also strictly improve the `1946702/1777231` file. -/
theorem scale1946702_walkConstant_lt_explicit_walkConstant :
    (877942096662978941421320944017453846170044332 /
      1400061678275254147960458533292168121959162775 : ℝ) <
      141880404522084842179170179120799841648175984587257 /
        226257879676335570657835564141472008411734763110400 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the `1946702/1777231` one. -/
theorem scale1946702_policyConstant_lt_explicit_policyConstant :
    (219485524165744735355330236004363461542511083 /
      1400061678275254147960458533292168121959162775 : ℝ) <
      141880404522084842179170179120799841648175984587257 /
        905031518705342282631342256565888033646939052441600 := by
  norm_num

/-- The new policy constant also strictly improves `3 / 20`. -/
theorem three_twentieths_lt_policyConstant :
    (3 / 20 : ℝ) < policyConstant := by
  norm_num [policyConstant]

/-- **A further improved explicit two-person lower bound for every no-lot rule.**
For every policy and every horizon, some valid play of exactly `n` choices
leaves one person short by at least
`141880404522084842179170179120799841648175984587257/905031518705342282631342256565888033646939052441600 * G * sqrt n`. -/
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
    (141880404522084842179170179120799841648175984587257 /
      226257879676335570657835564141472008411734763110400 : ℝ) * Real.sqrt n ≤
      walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (141880404522084842179170179120799841648175984587257 /
          905031518705342282631342256565888033646939052441600 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      141880404522084842179170179120799841648175984587257 /
        905031518705342282631342256565888033646939052441600 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale4011639
