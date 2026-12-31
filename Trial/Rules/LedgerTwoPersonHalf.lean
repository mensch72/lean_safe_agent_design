import Trial.Rules.LedgerTwoPersonValue

/-!
# A quadratic-variance upper bound for the two-person shortfall game

Write a deficit pair in mean/half-difference coordinates.  The terminal cost is
the mean plus the absolute half-difference.  Averaging over an offer's own lot
cancels the mean increment.  The two possible half-difference increments have
range at most `G`, so their lottery variance is at most `G² / 4`.  Concavity of
`sqrt` therefore gives an induction with constant `1 / 2`, improving the
exponential-potential constant `sqrt (log 2 / 2)`.
-/

namespace SafeAgents.Ledger.TwoPersonValue.SqrtHalf

open Finset SafeAgents.Ledger.TwoPersonOffers

/-- The mean of the two accumulated shortfalls. -/
noncomputable def mid (D : ℝ × ℝ) : ℝ := (D.1 + D.2) / 2

/-- Half the difference of the two accumulated shortfalls. -/
noncomputable def halfDiff (D : ℝ × ℝ) : ℝ := (D.1 - D.2) / 2

/-- The variance bound after `n` further choices. -/
noncomputable def sqrtBound (G : ℝ) (n : ℕ) (D : ℝ × ℝ) : ℝ :=
  mid D + Real.sqrt ((halfDiff D) ^ 2 + (n : ℝ) * G ^ 2 / 4)

/-- Lottery average over the two actions, in the same order as `Fintype.sum_bool`. -/
def actionAvg (o : Offer Bool Bool) (f : Bool → ℝ) : ℝ :=
  o.lot true * f true + o.lot false * f false

theorem lot_sum {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) :
    o.lot true + o.lot false = 1 := by
  simpa only [Fintype.sum_bool] using ho.law.2

theorem sum_lot_shiftMean {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) (j : Bool) :
    ∑ a, o.lot a * shiftMean o a j = 0 := by
  simp only [shiftMean, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [ho.law.2, one_mul]
  exact sub_self _

theorem actionAvg_shiftMean {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) (j : Bool) :
    actionAvg o (fun a => shiftMean o a j) = 0 := by
  have h := sum_lot_shiftMean ho j
  simpa only [Fintype.sum_bool, actionAvg] using h

theorem actionAvg_const {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) (c : ℝ) :
    actionAvg o (fun _ => c) = c := by
  change o.lot true * c + o.lot false * c = c
  rw [← add_mul, lot_sum ho, one_mul]

theorem actionAvg_add {o : Offer Bool Bool} (f g : Bool → ℝ) :
    actionAvg o (fun a => f a + g a) = actionAvg o f + actionAvg o g := by
  unfold actionAvg
  ring

theorem actionAvg_add_const {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (f : Bool → ℝ) (c : ℝ) :
    actionAvg o (fun a => f a + c) = actionAvg o f + c := by
  rw [actionAvg_add, actionAvg_const ho]

theorem min_le_actionAvg {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (f : Bool → ℝ) : min (f true) (f false) ≤ actionAvg o f := by
  calc
    min (f true) (f false) = (o.lot true + o.lot false) * min (f true) (f false) := by
      rw [lot_sum ho, one_mul]
    _ = o.lot true * min (f true) (f false) + o.lot false * min (f true) (f false) := by
      ring
    _ ≤ o.lot true * f true + o.lot false * f false :=
      add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (ho.law.1 true))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (ho.law.1 false))
    _ = actionAvg o f := rfl

/-- The terminal maximum is the mean plus the absolute half-difference. -/
theorem max_eq_mid_add_abs_halfDiff (D : ℝ × ℝ) :
    max D.1 D.2 = mid D + |halfDiff D| := by
  unfold mid halfDiff
  rcases le_total D.2 D.1 with h | h
  · rw [max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ (D.1 - D.2) / 2)]
    ring
  · rw [max_eq_right h, abs_of_nonpos (by linarith : (D.1 - D.2) / 2 ≤ 0)]
    ring

theorem sqrtBound_zero (G : ℝ) (D : ℝ × ℝ) : sqrtBound G 0 D = max D.1 D.2 := by
  rw [sqrtBound, Nat.cast_zero, zero_mul, zero_div, add_zero, Real.sqrt_sq_eq_abs]
  exact (max_eq_mid_add_abs_halfDiff D).symm

theorem actionAvg_mid_move {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) (D : ℝ × ℝ) :
    actionAvg o (fun a => mid (move D o a)) = mid D := by
  calc
    actionAvg o (fun a => mid (move D o a)) =
        actionAvg o (fun _ => mid D) +
          (actionAvg o (fun a => shiftMean o a true) +
            actionAvg o (fun a => shiftMean o a false)) / 2 := by
      unfold actionAvg mid move
      ring
    _ = mid D := by
      simp only [actionAvg_const ho, actionAvg_shiftMean ho]
      ring

theorem actionAvg_halfDiff_move {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (D : ℝ × ℝ) : actionAvg o (fun a => halfDiff (move D o a)) = halfDiff D := by
  calc
    actionAvg o (fun a => halfDiff (move D o a)) =
        actionAvg o (fun _ => halfDiff D) +
          (actionAvg o (fun a => shiftMean o a true) -
            actionAvg o (fun a => shiftMean o a false)) / 2 := by
      unfold actionAvg halfDiff move
      ring
    _ = halfDiff D := by
      simp only [actionAvg_const ho, actionAvg_shiftMean ho]
      ring

/-- The exact two-action variance identity in half-difference coordinates. -/
theorem actionAvg_sq_halfDiff_move {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (D : ℝ × ℝ) :
    actionAvg o (fun a => (halfDiff (move D o a)) ^ 2) =
      (halfDiff D) ^ 2 + o.lot true * o.lot false *
        (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2 := by
  have havg := actionAvg_halfDiff_move ho D
  have hlaw := lot_sum ho
  simp only [actionAvg] at havg ⊢
  rw [← havg]
  have hp : o.lot true = 1 - o.lot false := by linarith
  rw [hp]
  ring

/-- The range of the two new half-differences is at most `G`. -/
theorem halfDiff_move_range {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) (D : ℝ × ℝ) :
    |halfDiff (move D o true) - halfDiff (move D o false)| ≤ G := by
  rw [abs_le]
  constructor <;>
    dsimp only [halfDiff, move, shiftMean] <;>
    linarith [ho.nonneg true true, ho.nonneg true false,
      ho.nonneg false true, ho.nonneg false false,
      ho.le true true, ho.le true false, ho.le false true, ho.le false false]

/-- A two-point form of Jensen's inequality for `sqrt`. -/
theorem weighted_sqrt_le {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p * Real.sqrt x + q * Real.sqrt y ≤ Real.sqrt (p * x + q * y) := by
  have hleft : 0 ≤ p * Real.sqrt x + q * Real.sqrt y := by positivity
  have hright : 0 ≤ p * x + q * y := by positivity
  rw [Real.le_sqrt hleft hright]
  have hx' := Real.sq_sqrt hx
  have hy' := Real.sq_sqrt hy
  have hxy : 0 ≤ x + y - 2 * Real.sqrt x * Real.sqrt y := by
    nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  have hprod := mul_nonneg (mul_nonneg hp hq) hxy
  have hp' : p = 1 - q := by linarith
  rw [hp'] at hprod ⊢
  calc
    ((1 - q) * Real.sqrt x + q * Real.sqrt y) ^ 2 =
        (1 - q) * x + q * y -
          (1 - q) * q * (x + y - 2 * Real.sqrt x * Real.sqrt y) := by
      linear_combination (1 - q) ^ 2 * hx' + q ^ 2 * hy'
    _ ≤ (1 - q) * x + q * y := by linarith

theorem actionAvg_sqrt_le {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (x : Bool → ℝ) (hx : ∀ a, 0 ≤ x a) :
    actionAvg o (fun a => Real.sqrt (x a)) ≤ Real.sqrt (actionAvg o x) := by
  exact weighted_sqrt_le (ho.law.1 true) (ho.law.1 false) (lot_sum ho)
    (hx true) (hx false)

/-- One lottery-averaged variance step for the explicit bound. -/
theorem actionAvg_sqrtBound_le {G : ℝ} {o : Offer Bool Bool}
    (ho : o.Within G) (n : ℕ) (D : ℝ × ℝ) :
    actionAvg o (fun a => sqrtBound G n (move D o a)) ≤ sqrtBound G (n + 1) D := by
  have hC : 0 ≤ (n : ℝ) * G ^ 2 / 4 := by positivity
  have hsqrt := actionAvg_sqrt_le ho
    (fun a => (halfDiff (move D o a)) ^ 2 + (n : ℝ) * G ^ 2 / 4)
    (fun a => by positivity)
  have hsq := actionAvg_sq_halfDiff_move ho D
  have hrange := halfDiff_move_range ho D
  have hrange_sq : (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2 ≤ G ^ 2 := by
    rw [abs_le] at hrange
    nlinarith [mul_nonneg (by linarith : 0 ≤ G - (halfDiff (move D o true) -
      halfDiff (move D o false))) (by linarith : 0 ≤ G + (halfDiff (move D o true) -
      halfDiff (move D o false)))]
  have hpq : o.lot true * o.lot false ≤ 1 / 4 := by
    have hlaw := lot_sum ho
    nlinarith [sq_nonneg (o.lot true - o.lot false)]
  have hvar : o.lot true * o.lot false *
      (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2 ≤ G ^ 2 / 4 := by
    have h := mul_le_mul hpq hrange_sq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  unfold sqrtBound
  rw [actionAvg_add, actionAvg_mid_move ho]
  apply add_le_add le_rfl
  calc
    actionAvg o (fun a => Real.sqrt ((halfDiff (move D o a)) ^ 2 + (n : ℝ) * G ^ 2 / 4))
        ≤ Real.sqrt (actionAvg o
          (fun a => (halfDiff (move D o a)) ^ 2 + (n : ℝ) * G ^ 2 / 4)) := hsqrt
    _ ≤ Real.sqrt ((halfDiff D) ^ 2 + (↑(n + 1) : ℝ) * G ^ 2 / 4) := by
      apply Real.sqrt_le_sqrt
      rw [actionAvg_add_const ho, hsq]
      push_cast
      nlinarith

/-- The finite-horizon value is at most the mean plus the square-root variance bound. -/
theorem value_le_sqrtBound {G : ℝ} (hG : 0 ≤ G) : ∀ (n : ℕ) (D : ℝ × ℝ),
    value G n D ≤ sqrtBound G n D
  | 0, D => by rw [value, sqrtBound_zero]
  | n + 1, D => by
    change sSup (nextValues G (value G n) D) ≤ sqrtBound G (n + 1) D
    apply csSup_le (nextValues_nonempty hG _ _)
    rintro x ⟨o, ho, rfl⟩
    have hmin : min (value G n (move D o false)) (value G n (move D o true)) ≤
        min (sqrtBound G n (move D o false)) (sqrtBound G n (move D o true)) :=
      min_le_min (value_le_sqrtBound hG n _) (value_le_sqrtBound hG n _)
    have havg : min (sqrtBound G n (move D o false)) (sqrtBound G n (move D o true)) ≤
        actionAvg o (fun a => sqrtBound G n (move D o a)) := by
      simpa only [actionAvg, min_comm] using
        (min_le_actionAvg ho (fun a => sqrtBound G n (move D o a)))
    exact hmin.trans (havg.trans (actionAvg_sqrtBound_le ho n D))

/-- At the origin the variance bound has the explicit constant `1 / 2`. -/
theorem value_sqrt_half {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    value G n (0, 0) ≤ (G / 2) * Real.sqrt n := by
  have h := value_le_sqrtBound hG n (0, 0)
  have heq : sqrtBound G n (0, 0) = (G / 2) * Real.sqrt n := by
    calc
      sqrtBound G n (0, 0) = Real.sqrt ((n : ℝ) * G ^ 2 / 4) := by
        simp [sqrtBound, mid, halfDiff]
      _ = Real.sqrt ((G / 2) ^ 2 * (n : ℝ)) := by congr 1; ring
      _ = Real.sqrt ((G / 2) ^ 2) * Real.sqrt n :=
        Real.sqrt_mul (sq_nonneg (G / 2)) _
      _ = (G / 2) * Real.sqrt n := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : 0 ≤ G / 2)]
  rwa [heq] at h

/-- The new constant is strictly below the exponential-potential constant. -/
theorem half_lt_sqrt_log_two_div_two :
    (1 / 2 : ℝ) < Real.sqrt (Real.log 2 / 2) := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hlog : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;> norm_num
  nlinarith

/-- For positive `G` and a positive horizon, the new bound is strictly smaller than
`value_sqrt`'s bound. -/
theorem value_sqrt_half_strictly_better {G : ℝ} (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    (G / 2) * Real.sqrt n < G * Real.sqrt ((n : ℝ) * Real.log 2 / 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hfactor : Real.sqrt ((n : ℝ) * Real.log 2 / 2) =
      Real.sqrt n * Real.sqrt (Real.log 2 / 2) := by
    rw [show (n : ℝ) * Real.log 2 / 2 = (n : ℝ) * (Real.log 2 / 2) by ring,
      Real.sqrt_mul (Nat.cast_nonneg n)]
  rw [hfactor]
  calc
    (G / 2) * Real.sqrt n = G * ((1 / 2) * Real.sqrt n) := by ring
    _ < G * (Real.sqrt (Real.log 2 / 2) * Real.sqrt n) :=
      mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right half_lt_sqrt_log_two_div_two hnsqrt) hG
    _ = G * (Real.sqrt n * Real.sqrt (Real.log 2 / 2)) := by ring

/-- The game value itself is strictly below the old exponential-potential bound
at every positive horizon. -/
theorem value_lt_exponential_bound {G : ℝ} (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    value G n (0, 0) < G * Real.sqrt ((n : ℝ) * Real.log 2 / 2) :=
  (value_sqrt_half hG.le n).trans_lt (value_sqrt_half_strictly_better hG hn)

end SafeAgents.Ledger.TwoPersonValue.SqrtHalf
