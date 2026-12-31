import Trial.Rules.LedgerTwoPersonSynthesis

/-!
# A sharper two-person lower bound from eighth-order walk moments

The two-kind construction in `LedgerMany` reduces the loss to the mean absolute
value of a simple symmetric random walk.  The old quartic estimate gives the
constant `1 / (4 * sqrt 3)`.  Here an eighth-order polynomial minorant gives
`walk n 0 ≥ (3 / 5) * sqrt n`, and hence the explicit loss constant `3 / 20`.
-/

namespace SafeAgents.Ledger.TwoPersonWalkEight

/-- The `2*k`-th moment after `t` simple random-walk steps, starting at `d`. -/
noncomputable def moment (k : ℕ) : ℕ → ℝ → ℝ
  | 0, d => d ^ (2 * k)
  | t + 1, d => (moment k t (d + 1) + moment k t (d - 1)) / 2

/-- The scaled eighth-order polynomial used below. -/
noncomputable def poly (a t : ℝ) : ℝ :=
  (24 / 25 : ℝ) * a * t ^ 2 - (37 / 200 : ℝ) * a ^ 3 * t ^ 4 +
    (27 / 1280 : ℝ) * a ^ 5 * t ^ 6 - (1 / 1024 : ℝ) * a ^ 7 * t ^ 8

/-- The first polynomial in the exact half-line certificate. -/
noncomputable def certF (x : ℝ) : ℝ :=
  1 - (4 / 5 : ℝ) * x + (1 / 16 : ℝ) * x ^ 3

/-- The second polynomial in the exact half-line certificate. -/
noncomputable def certG (x : ℝ) : ℝ :=
  -(4 / 5 : ℝ) + (2 / 5 : ℝ) * x + (1 / 16 : ℝ) * x ^ 2 -
    (1 / 32 : ℝ) * x ^ 3

/-- On the nonnegative half-line, `poly a t` is below `t`.  The proof is the
literal sum-of-squares identity `t - poly a t = t * (F^2 + a*t*G^2)`. -/
theorem poly_le_of_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : poly a t ≤ t := by
  have hF : 0 ≤ (certF (a * t)) ^ 2 := sq_nonneg _
  have hG : 0 ≤ (certG (a * t)) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ (a * t) * (certG (a * t)) ^ 2 :=
    mul_nonneg (mul_nonneg ha.le ht) hG
  have hsum : 0 ≤ (certF (a * t)) ^ 2 + (a * t) * (certG (a * t)) ^ 2 :=
    add_nonneg hF hprod
  have h := mul_nonneg ht hsum
  have hid : t - poly a t =
      t * ((certF (a * t)) ^ 2 + (a * t) * (certG (a * t)) ^ 2) := by
    simp only [poly, certF, certG]
    field_simp [ha.ne']
    ring
  linarith

/-- The eighth-order polynomial minorizes the absolute value. -/
theorem poly_le_abs {a : ℝ} (ha : 0 < a) (x : ℝ) : poly a x ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact poly_le_of_nonneg ha hx
  · rw [abs_of_nonpos hx]
    have h := poly_le_of_nonneg ha (neg_nonneg.mpr hx)
    dsimp only [poly] at h ⊢
    convert h using 1; ring

/-- The polynomial evaluated on the four even walk moments. -/
noncomputable def momentPoly (a : ℝ) (t : ℕ) (d : ℝ) : ℝ :=
  (24 / 25 : ℝ) * a * moment 1 t d - (37 / 200 : ℝ) * a ^ 3 * moment 2 t d +
    (27 / 1280 : ℝ) * a ^ 5 * moment 3 t d - (1 / 1024 : ℝ) * a ^ 7 * moment 4 t d

/-- The eighth-order minorant remains below the mean absolute walk after any
number of steps. -/
theorem momentPoly_le_walk {a : ℝ} (ha : 0 < a) (t : ℕ) (d : ℝ) :
    momentPoly a t d ≤ walk t d := by
  induction t generalizing d with
  | zero =>
      change poly a d ≤ |d|
      exact poly_le_abs ha d
  | succ t ih =>
      have h1 := ih (d + 1)
      have h2 := ih (d - 1)
      simp only [momentPoly, moment, walk] at *
      linarith

/-- The second moment of the walk. -/
theorem moment_one (t : ℕ) (d : ℝ) : moment 1 t d = d ^ 2 + t := by
  induction t generalizing d with
  | zero => simp [moment]
  | succ t ih =>
      simp only [moment]
      rw [ih, ih]
      push_cast
      ring

/-- The fourth moment of the walk. -/
theorem moment_two (t : ℕ) (d : ℝ) :
    moment 2 t d = d ^ 4 + 6 * d ^ 2 * t + 3 * t ^ 2 - 2 * t := by
  induction t generalizing d with
  | zero => simp [moment]
  | succ t ih =>
      simp only [moment]
      rw [ih, ih]
      push_cast
      ring

/-- The sixth moment of the walk. -/
theorem moment_three (t : ℕ) (d : ℝ) :
    moment 3 t d = d ^ 6 + 15 * d ^ 4 * t + 45 * d ^ 2 * t ^ 2 -
      30 * d ^ 2 * t + 15 * t ^ 3 - 30 * t ^ 2 + 16 * t := by
  induction t generalizing d with
  | zero => simp [moment]
  | succ t ih =>
      simp only [moment]
      rw [ih, ih]
      push_cast
      ring

/-- The eighth moment of the walk. -/
theorem moment_four (t : ℕ) (d : ℝ) :
    moment 4 t d = d ^ 8 + 28 * d ^ 6 * t + 210 * d ^ 4 * t ^ 2 -
      140 * d ^ 4 * t + 420 * d ^ 2 * t ^ 3 - 840 * d ^ 2 * t ^ 2 +
      448 * d ^ 2 * t + 105 * t ^ 4 - 420 * t ^ 3 + 588 * t ^ 2 - 272 * t := by
  induction t generalizing d with
  | zero => simp [moment]
  | succ t ih =>
      simp only [moment]
      rw [ih, ih]
      push_cast
      ring

/-- For every horizon at least two, the mean absolute walk is at least
`(3/5) * sqrt n`.  The rational coefficients come from evaluating the
certificate at scale `a = 1 / sqrt n`. -/
theorem walk_three_fifths_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (3 / 5 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  set r := Real.sqrt (n : ℝ) with hrdef
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := Real.sqrt_pos.2 hnpos
  have hr2 : r ^ 2 = (n : ℝ) := by
    rw [hrdef, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h := momentPoly_le_walk (a := 1 / r) (by positivity) n 0
  have heq : momentPoly (1 / r) n 0 =
      (15843 / 25600 : ℝ) * r + (943 / 6400 : ℝ) / r -
        (303 / 1280 : ℝ) / r ^ 3 + (17 / 64 : ℝ) / r ^ 5 := by
    simp only [momentPoly, moment_one, moment_two, moment_three, moment_four]
    norm_num
    rw [← hr2]
    field_simp [hr.ne']
    ring
  rw [heq] at h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hxx : (n : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn2)]
  have hc : (-303 / 1280 : ℝ) * (n : ℝ) ^ 2 / 2 ≤
      (-303 / 1280 : ℝ) * (n : ℝ) := by
    have := mul_le_mul_of_nonpos_left hxx (by norm_num : (-303 / 1280 : ℝ) ≤ 0)
    nlinarith
  have h3 : 0 ≤ (483 / 25600 : ℝ) * (n : ℝ) ^ 3 := by positivity
  have h2 : 0 ≤ (371 / 12800 : ℝ) * (n : ℝ) ^ 2 := by positivity
  have hP : 0 ≤ (483 / 25600 : ℝ) * (n : ℝ) ^ 3 +
      (943 / 6400 : ℝ) * (n : ℝ) ^ 2 - (303 / 1280 : ℝ) * (n : ℝ) + 17 / 64 := by
    nlinarith
  have hfrac : 0 ≤ ((483 / 25600 : ℝ) * (n : ℝ) ^ 3 +
      (943 / 6400 : ℝ) * (n : ℝ) ^ 2 - (303 / 1280 : ℝ) * (n : ℝ) + 17 / 64) /
      r ^ 5 := div_nonneg hP (by positivity)
  have hid : (15843 / 25600 : ℝ) * r + (943 / 6400 : ℝ) / r -
      (303 / 1280 : ℝ) / r ^ 3 + (17 / 64 : ℝ) / r ^ 5 - (3 / 5 : ℝ) * r =
      ((483 / 25600 : ℝ) * (n : ℝ) ^ 3 + (943 / 6400 : ℝ) * (n : ℝ) ^ 2 -
        (303 / 1280 : ℝ) * (n : ℝ) + 17 / 64) / r ^ 5 := by
    rw [← hr2]
    field_simp [hr.ne']
    ring
  have hdiff : 0 ≤ (15843 / 25600 : ℝ) * r + (943 / 6400 : ℝ) / r -
      (303 / 1280 : ℝ) / r ^ 3 + (17 / 64 : ℝ) / r ^ 5 - (3 / 5 : ℝ) * r := by
    rw [hid]
    exact hfrac
  rw [hrdef]
  linarith

/-- **A sharper mean-absolute-random-walk bound.**  For every horizon `n`,
`walk n 0 ≥ (3/5) * sqrt n`. -/
theorem walk_three_fifths (n : ℕ) : (3 / 5 : ℝ) * Real.sqrt n ≤ walk n 0 := by
  by_cases h0 : n = 0
  · subst n
    simp [walk]
  by_cases h1 : n = 1
  · subst n
    norm_num [walk]
  exact walk_three_fifths_of_two_le (by omega)

end SafeAgents.Ledger.TwoPersonWalkEight

namespace SafeAgents.Ledger

open SafeAgents.Ledger.TwoPersonWalkEight

/-- **An improved explicit two-person lower bound for every no-lot rule.**
For every policy and every horizon `n`, there is a valid play of exactly `n`
choices in which one person lacks at least `(3/20) * G * sqrt n`. -/
theorem two_person_no_lot_lower_bound_three_twentieths {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - (3 / 20 : ℝ) * G * Real.sqrt n := by
  obtain ⟨l, hl, hlen, j, hj⟩ := owed_play hG w n [] (by simp)
  refine ⟨l, hl, by simpa using hlen, j, ?_⟩
  have howed : owed G w n [] = G / 4 * walk n 0 := by simp [owed, due, got]
  rw [howed] at hj
  have hwalk := mul_le_mul_of_nonneg_left (walk_three_fifths n) (show 0 ≤ G / 4 by positivity)
  have heq : (3 / 20 : ℝ) * G * Real.sqrt n = (G / 4) * ((3 / 5 : ℝ) * Real.sqrt n) := by
    ring
  rw [heq]
  exact hj.trans (sub_le_sub_left hwalk _)

/-- The new constant `3/20` is strictly larger than the previous `1/(4*sqrt 3)`. -/
theorem sharp_constant_lt_three_twentieths :
    (1 / (4 * Real.sqrt 3) : ℝ) < 3 / 20 := by
  have h53 : (5 / 3 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3)]
    norm_num
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 3) (by norm_num : (0 : ℝ) < 20)]
  nlinarith

end SafeAgents.Ledger
