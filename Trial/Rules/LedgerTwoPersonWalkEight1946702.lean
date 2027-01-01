import Trial.Rules.LedgerTwoPersonWalkEight118235

/-!
# A near-optimal scale for the eighth-moment two-person walk bound

The eighth-moment minorant is evaluated at `a = (1946702/1777231) / sqrt n`.
This is the next continued-fraction convergent after `118235/107942`.
Its finite-horizon correction is a nonnegative quadratic for every `n ≥ 2`.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale1946702

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- A continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 1946702 / 1777231

/-- The exact leading coefficient at scale `a = (1946702/1777231) / sqrt n`. -/
noncomputable def walkConstant : ℝ := 877942096662978941421320944017453846170044332 / 1400061678275254147960458533292168121959162775

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := 219485524165744735355330236004363461542511083 / 1400061678275254147960458533292168121959162775

lemma scale_eq : scale = (1946702 / 1777231 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (877942096662978941421320944017453846170044332 / 1400061678275254147960458533292168121959162775 : ℝ) := rfl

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
    0 ≤ (1480686095279390509222860574822387303707942791 / 5600246713101016591841834133168672487836651100 : ℝ) * (n : ℝ) ^ 2 -
      (310349006364599304446912528076002897488694997 / 560024671310101659184183413316867248783665110 : ℝ) * (n : ℝ) +
      1655451079838300791249731743093372231721902 / 3294262772412362701083431843040395581080383 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn20 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hn2
  have hquad : 0 ≤ (1480686095279390509222860574822387303707942791 / 5600246713101016591841834133168672487836651100 : ℝ) *
      ((n : ℝ) - 2) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hlin : 0 ≤ (1409627158735784496211158509264760119972410597 / 2800123356550508295920917066584336243918325550 : ℝ) *
      ((n : ℝ) - 2) :=
    mul_nonneg (by norm_num) hn20
  have hconst : 0 ≤ (632507772387671823269433925257056014746276156 / 1400061678275254147960458533292168121959162775 : ℝ) := by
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
  have h := momentPoly_le_walk (a := (1946702 / 1777231 : ℝ) / r) (by positivity) n 0
  have heq : momentPoly ((1946702 / 1777231 : ℝ) / r) n 0 =
      (877942096662978941421320944017453846170044332 / 1400061678275254147960458533292168121959162775 : ℝ) * r +
        (1480686095279390509222860574822387303707942791 / 5600246713101016591841834133168672487836651100 : ℝ) / r -
        (310349006364599304446912528076002897488694997 / 560024671310101659184183413316867248783665110 : ℝ) / r ^ 3 +
        (1655451079838300791249731743093372231721902 / 3294262772412362701083431843040395581080383 : ℝ) / r ^ 5 := by
    simp only [momentPoly, moment_one, moment_two, moment_three, moment_four]
    norm_num
    rw [← hr2]
    field_simp [hr.ne']
    ring
  rw [heq] at h
  have hP := correction_numerator_nonneg hn
  have hfrac : 0 ≤ ((1480686095279390509222860574822387303707942791 / 5600246713101016591841834133168672487836651100 : ℝ) *
      (n : ℝ) ^ 2 -
      (310349006364599304446912528076002897488694997 / 560024671310101659184183413316867248783665110 : ℝ) * (n : ℝ) +
      1655451079838300791249731743093372231721902 / 3294262772412362701083431843040395581080383) / r ^ 5 :=
    div_nonneg hP (by positivity)
  have hid :
      (877942096662978941421320944017453846170044332 / 1400061678275254147960458533292168121959162775 : ℝ) * r +
        (1480686095279390509222860574822387303707942791 / 5600246713101016591841834133168672487836651100 : ℝ) / r -
        (310349006364599304446912528076002897488694997 / 560024671310101659184183413316867248783665110 : ℝ) / r ^ 3 +
        (1655451079838300791249731743093372231721902 / 3294262772412362701083431843040395581080383 : ℝ) / r ^ 5 -
        walkConstant * r =
      ((1480686095279390509222860574822387303707942791 / 5600246713101016591841834133168672487836651100 : ℝ) * (n : ℝ) ^ 2 -
        (310349006364599304446912528076002897488694997 / 560024671310101659184183413316867248783665110 : ℝ) * (n : ℝ) +
        1655451079838300791249731743093372231721902 / 3294262772412362701083431843040395581080383) / r ^ 5 := by
    rw [walkConstant_eq, ← hr2]
    field_simp [hr.ne']
    ring
  have hdiff : 0 ≤
      (877942096662978941421320944017453846170044332 / 1400061678275254147960458533292168121959162775 : ℝ) * r +
        (1480686095279390509222860574822387303707942791 / 5600246713101016591841834133168672487836651100 : ℝ) / r -
        (310349006364599304446912528076002897488694997 / 560024671310101659184183413316867248783665110 : ℝ) / r ^ 3 +
        (1655451079838300791249731743093372231721902 / 3294262772412362701083431843040395581080383 : ℝ) / r ^ 5 -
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

/-- The next convergent strictly improves the `118235/107942` walk constant. -/
theorem scale118235_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.WalkEightScale118235.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.WalkEightScale118235.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `118235/107942` one. -/
theorem scale118235_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.WalkEightScale118235.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.WalkEightScale118235.policyConstant_eq, policyConstant_eq]
  linarith [scale118235_walkConstant_lt_walkConstant]

/-- The literal walk constants also strictly improve the `118235/107942` file. -/
theorem scale118235_walkConstant_lt_explicit_walkConstant :
    (548178363991387105910918012734433437593 / 874184667987942739871364416445933813760 : ℝ) <
      877942096662978941421320944017453846170044332 / 1400061678275254147960458533292168121959162775 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the `118235/107942` one. -/
theorem scale118235_policyConstant_lt_explicit_policyConstant :
    (548178363991387105910918012734433437593 / 3496738671951770959485457665783735255040 : ℝ) <
      219485524165744735355330236004363461542511083 / 1400061678275254147960458533292168121959162775 := by
  norm_num

/-- The new policy constant also strictly improves `3 / 20`. -/
theorem three_twentieths_lt_policyConstant :
    (3 / 20 : ℝ) < policyConstant := by
  norm_num [policyConstant]

/-- **A further improved explicit two-person lower bound for every no-lot rule.**
For every policy and every horizon, some valid play of exactly `n` choices
leaves one person short by at least
`219485524165744735355330236004363461542511083/1400061678275254147960458533292168121959162775 * G * sqrt n`. -/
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
    (877942096662978941421320944017453846170044332 / 1400061678275254147960458533292168121959162775 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (219485524165744735355330236004363461542511083 / 1400061678275254147960458533292168121959162775 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < 219485524165744735355330236004363461542511083 / 1400061678275254147960458533292168121959162775 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale1946702
