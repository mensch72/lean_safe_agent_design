import Trial.Rules.LedgerTwoPersonWalkEightScaled

/-!
# An optimized scale for the eighth-moment two-person walk bound

The eighth-moment minorant is evaluated at `a = (219/200) / sqrt n`.
Its leading coefficient is strictly larger than the coefficient at the
previous scale `11/10`, and its finite-horizon correction is a nonnegative
quadratic for every `n ≥ 2`.
-/

namespace SafeAgents.Rough.Cap4.WalkEightScaleOptimized

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The optimized rational scale, before division by `sqrt n`. -/
noncomputable def scale : ℝ := 219 / 200

/-- The exact leading coefficient at scale `a = (219/200) / sqrt n`. -/
noncomputable def walkConstant : ℝ := 1643836175452440081 / 2621440000000000000

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ := 1643836175452440081 / 10485760000000000000

lemma scale_eq : scale = (219 / 200 : ℝ) := rfl

lemma walkConstant_eq : walkConstant = (1643836175452440081 / 2621440000000000000 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

/-- The finite-horizon correction is nonnegative. In terms of `n - 2`, its
numerator is a sum of three nonnegative terms. -/
lemma correction_numerator_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (172869624819863919 / 655360000000000000 : ℝ) * (n : ℝ) ^ 2 -
      (1810634994131831433 / 3276800000000000000 : ℝ) * (n : ℝ) +
      410731229541507363 / 819200000000000000 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn20 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hn2
  have hquad : 0 ≤ (172869624819863919 / 655360000000000000 : ℝ) *
      ((n : ℝ) - 2) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hlin : 0 ≤ (1646757502265446947 / 3276800000000000000 : ℝ) *
      ((n : ℝ) - 2) :=
    mul_nonneg (by norm_num) hn20
  have hconst : 0 ≤ (739523713149822483 / 1638400000000000000 : ℝ) := by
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
  have h := momentPoly_le_walk (a := (219 / 200 : ℝ) / r) (by positivity) n 0
  have heq : momentPoly ((219 / 200 : ℝ) / r) n 0 =
      (1643836175452440081 / 2621440000000000000 : ℝ) * r +
        (172869624819863919 / 655360000000000000 : ℝ) / r -
        (1810634994131831433 / 3276800000000000000 : ℝ) / r ^ 3 +
        (410731229541507363 / 819200000000000000 : ℝ) / r ^ 5 := by
    simp only [momentPoly, moment_one, moment_two, moment_three, moment_four]
    norm_num
    rw [← hr2]
    field_simp [hr.ne']
    ring
  rw [heq] at h
  have hP := correction_numerator_nonneg hn
  have hfrac : 0 ≤ ((172869624819863919 / 655360000000000000 : ℝ) *
      (n : ℝ) ^ 2 -
      (1810634994131831433 / 3276800000000000000 : ℝ) * (n : ℝ) +
      410731229541507363 / 819200000000000000) / r ^ 5 :=
    div_nonneg hP (by positivity)
  have hid :
      (1643836175452440081 / 2621440000000000000 : ℝ) * r +
        (172869624819863919 / 655360000000000000 : ℝ) / r -
        (1810634994131831433 / 3276800000000000000 : ℝ) / r ^ 3 +
        (410731229541507363 / 819200000000000000 : ℝ) / r ^ 5 -
        walkConstant * r =
      ((172869624819863919 / 655360000000000000 : ℝ) * (n : ℝ) ^ 2 -
        (1810634994131831433 / 3276800000000000000 : ℝ) * (n : ℝ) +
        410731229541507363 / 819200000000000000) / r ^ 5 := by
    rw [walkConstant_eq, ← hr2]
    field_simp [hr.ne']
    ring
  have hdiff : 0 ≤
      (1643836175452440081 / 2621440000000000000 : ℝ) * r +
        (172869624819863919 / 655360000000000000 : ℝ) / r -
        (1810634994131831433 / 3276800000000000000 : ℝ) / r ^ 3 +
        (410731229541507363 / 819200000000000000 : ℝ) / r ^ 5 -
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

/-- The optimized scale strictly improves the previous eighth-moment walk constant. -/
theorem old_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.WalkEightScaled.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.WalkEightScaled.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the previous policy constant. -/
theorem old_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.WalkEightScaled.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.WalkEightScaled.policyConstant_eq, policyConstant_eq]
  linarith [old_walkConstant_lt_walkConstant]

/-- The new policy constant also strictly improves the previous `3 / 20`. -/
theorem three_twentieths_lt_policyConstant :
    (3 / 20 : ℝ) < policyConstant := by
  norm_num [policyConstant]

/-- **An improved explicit two-person lower bound for every no-lot rule.**
For every policy and every horizon, some valid play of exactly `n` choices
leaves one person short by at least
`1643836175452440081/10485760000000000000 * G * sqrt n`. -/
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
    (1643836175452440081 / 2621440000000000000 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (1643836175452440081 / 10485760000000000000 : ℝ) * G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) < 1643836175452440081 / 10485760000000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.WalkEightScaleOptimized
