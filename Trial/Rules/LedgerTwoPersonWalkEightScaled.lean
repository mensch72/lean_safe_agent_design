import Trial.Rules.LedgerTwoPersonWalkEight

/-!
# A rescaled eighth-moment lower bound for the two-person walk

The eighth-moment minorant in `LedgerTwoPersonWalkEight` is evaluated at
`a = (11/10) / sqrt n`. Its leading coefficient is
`1284200049 / 2048000000`, and the finite-horizon correction is a positive
quadratic for every `n ≥ 2`. The resulting no-lot policy loss constant is
`1284200049 / 8192000000`, strictly larger than the previous `3 / 20`.
-/

namespace SafeAgents.Rough.Cap4.WalkEightScaled

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The exact leading coefficient at scale `a = (11/10) / sqrt n`. -/
noncomputable def walkConstant : ℝ := 1284200049 / 2048000000

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := 1284200049 / 8192000000

lemma walkConstant_eq : walkConstant = (1284200049 / 2048000000 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

/-- The finite-horizon correction is nonnegative. In terms of `n - 2`, its
numerator is a sum of three nonnegative terms:
`B*(n-2)^2 + A*(n-2) + C`, with `B`, `A`, and `C` positive. -/
lemma correction_numerator_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (139569991 / 512000000 : ℝ) * (n : ℝ) ^ 2 -
      (1473133497 / 2560000000 : ℝ) * (n : ℝ) +
      331281907 / 640000000 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn20 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hn2
  have hquad : 0 ≤ (139569991 / 512000000 : ℝ) * ((n : ℝ) - 2) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hlin : 0 ≤ (1318266323 / 2560000000 : ℝ) * ((n : ℝ) - 2) :=
    mul_nonneg (by norm_num) hn20
  have hconst : 0 ≤ (585130227 / 1280000000 : ℝ) := by norm_num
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
  have h := momentPoly_le_walk (a := (11 / 10 : ℝ) / r) (by positivity) n 0
  have heq : momentPoly ((11 / 10 : ℝ) / r) n 0 =
      (1284200049 / 2048000000 : ℝ) * r +
        (139569991 / 512000000 : ℝ) / r -
        (1473133497 / 2560000000 : ℝ) / r ^ 3 +
        (331281907 / 640000000 : ℝ) / r ^ 5 := by
    simp only [momentPoly, moment_one, moment_two, moment_three, moment_four]
    norm_num
    rw [← hr2]
    field_simp [hr.ne']
    ring
  rw [heq] at h
  have hP := correction_numerator_nonneg hn
  have hfrac : 0 ≤ ((139569991 / 512000000 : ℝ) * (n : ℝ) ^ 2 -
      (1473133497 / 2560000000 : ℝ) * (n : ℝ) +
      331281907 / 640000000) / r ^ 5 :=
    div_nonneg hP (by positivity)
  have hid :
      (1284200049 / 2048000000 : ℝ) * r +
        (139569991 / 512000000 : ℝ) / r -
        (1473133497 / 2560000000 : ℝ) / r ^ 3 +
        (331281907 / 640000000 : ℝ) / r ^ 5 -
        walkConstant * r =
      ((139569991 / 512000000 : ℝ) * (n : ℝ) ^ 2 -
        (1473133497 / 2560000000 : ℝ) * (n : ℝ) +
        331281907 / 640000000) / r ^ 5 := by
    rw [walkConstant_eq, ← hr2]
    field_simp [hr.ne']
    ring
  have hdiff : 0 ≤
      (1284200049 / 2048000000 : ℝ) * r +
        (139569991 / 512000000 : ℝ) / r -
        (1473133497 / 2560000000 : ℝ) / r ^ 3 +
        (331281907 / 640000000 : ℝ) / r ^ 5 -
        walkConstant * r := by
    rw [hid]
    exact hfrac
  rw [hrdef]
  linarith

/-- The rescaled eighth-moment bound at every horizon, including zero and one. -/
theorem walkConstant_mul_sqrt_le_walk (n : ℕ) :
    walkConstant * Real.sqrt n ≤ walk n 0 := by
  by_cases h0 : n = 0
  · subst n
    simp [walk, walkConstant_eq]
  by_cases h1 : n = 1
  · subst n
    norm_num [walk, walkConstant_eq]
  exact walkConstant_mul_sqrt_le_walk_of_two_le (by omega)

/-- The new policy constant strictly improves the previous `3 / 20`. -/
theorem three_twentieths_lt_policyConstant :
    (3 / 20 : ℝ) < policyConstant := by
  norm_num [policyConstant]

/-- **An improved explicit two-person lower bound for every no-lot rule.**
For every policy and every horizon, some valid play of exactly `n` choices
leaves one person short by at least
`1284200049/8192000000 * G * sqrt n`. -/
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
    (1284200049 / 2048000000 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (1284200049 / 8192000000 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < 1284200049 / 8192000000 := by
  norm_num

end SafeAgents.Rough.Cap4.WalkEightScaled
