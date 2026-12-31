import Trial.Power.Axioms.TwoRatesChoiceWait

/-!
# Bounded promise sums for contracting choice counts

The growing-count criterion in `TwoRatesChoices` assumes `1 < A`.  This module
completes the contracting case `0 < A < 1`: the wait counts are uniformly
bounded, so the general promise-sum criterion applies with factor `A`.  In
particular, boundedness is equivalent to `A < g`, independently of `θ`.
-/

namespace SafeAgents.TwoRates

open Filter

/-- For a contracting count factor, an explicit uniform bound on the promise
sum when `A < g`. -/
theorem promiseSum_waitCount_le_of_lt_of_lt_one {κ g θ A Vx0 Vy0 : ℝ}
    (hκ : 0 ≤ κ) (hg1 : g < 1) (hθ : 0 < θ) (hA0 : 0 < A) (hA1 : A < 1)
    (hΔ : 0 ≤ Vy0 - Vx0) (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) (hAg : A < g)
    (K : ℕ) :
    promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K ≤
      κ * (1 - g) * θ * (Vy0 - Vx0) * (A / (g - A)) := by
  apply promiseSum_le_of_lt (M := 1 / (1 - A) + Vy0) hκ hA0 hAg hg1 hθ hΔ
  · intro j _ _
    exact one_le_waitCount hA0.le hVx j
  · intro j _ _
    exact waitCount_sub A Vx0 Vy0 j
  · intro j _ _
    exact waitCount_le_of_lt_one hA0.le hA1 hVy j

/-- For a contracting count factor with `g ≤ A`, the promise sums tend to
positive infinity. -/
theorem tendsto_promiseSum_waitCount_atTop_of_le_of_lt_one {κ g θ A Vx0 Vy0 : ℝ}
    (hκ : 0 < κ) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hA0 : 0 < A) (hA1 : A < 1) (hΔ : 0 < Vy0 - Vx0)
    (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) (hgA : g ≤ A) :
    Tendsto (fun K : ℕ =>
      promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K) atTop atTop := by
  have hM : 1 ≤ 1 / (1 - A) + Vy0 := by
    have h : 0 ≤ 1 / (1 - A) := by positivity
    linarith
  apply promiseSum_tendsto_atTop_of_ge (M := 1 / (1 - A) + Vy0)
    hκ hg0 hg1 hθ hM hΔ hgA hA0
  · intro j _
    exact one_le_waitCount hA0.le hVx j
  · intro j _
    exact waitCount_sub A Vx0 Vy0 j
  · intro j _
    exact waitCount_le_of_lt_one hA0.le hA1 hVy j

/-- **Contracting choice counts:** for `0 < A < 1`, the promise sums are
bounded above exactly when `A < g`. -/
theorem promiseSum_waitCount_bounded_iff_of_lt_one {κ g θ A Vx0 Vy0 : ℝ}
    (hκ : 0 < κ) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hA0 : 0 < A) (hA1 : A < 1) (hΔ : 0 < Vy0 - Vx0)
    (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) :
    (∃ C : ℝ, ∀ K : ℕ,
      promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K ≤ C) ↔ A < g := by
  have hM : 1 ≤ 1 / (1 - A) + Vy0 := by
    have h : 0 ≤ 1 / (1 - A) := by positivity
    linarith
  apply promiseSum_bounded_iff (M := 1 / (1 - A) + Vy0)
    hκ hg0 hg1 hθ hM hΔ hA0
  · intro j _
    exact one_le_waitCount hA0.le hVx j
  · intro j _
    exact waitCount_sub A Vx0 Vy0 j
  · intro j _
    exact waitCount_le_of_lt_one hA0.le hA1 hVy j

/-- **Choices during a contracting wait:** with `m > 0` choices and count
factor `m * expFactor ωH d ^ ζ < 1`, boundedness of the promise sums is
exactly the rate inequality `ωr + log m / d < ζ * ωH`. -/
theorem choiceWait_promiseSum_bounded_iff_of_count_lt_one {m : ℕ} (hm : 0 < m)
    {ζ ωH ωr d κ θ Vx0 Vy0 : ℝ} (hd : 0 < d) (hωr : 0 < ωr)
    (hκ : 0 < κ) (hθ : 0 < θ)
    (hA1 : (m : ℝ) * expFactor ωH d ^ ζ < 1)
    (hΔ : 0 < Vy0 - Vx0) (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) :
    (∃ C : ℝ, ∀ K : ℕ,
      promiseSum κ (expFactor ωr d) θ
        (waitCount ((m : ℝ) * expFactor ωH d ^ ζ) Vx0)
        (waitCount ((m : ℝ) * expFactor ωH d ^ ζ) Vy0) K ≤ C) ↔
      ωr + Real.log (m : ℝ) / d < ζ * ωH := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hA0 : 0 < (m : ℝ) * expFactor ωH d ^ ζ :=
    mul_pos hm0 (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hbounded := promiseSum_waitCount_bounded_iff_of_lt_one
    (g := expFactor ωr d) (A := (m : ℝ) * expFactor ωH d ^ ζ)
    hκ (show 0 < expFactor ωr d from Real.exp_pos _)
    (expFactor_lt_one hωr hd) hθ hA0 hA1 hΔ hVx hVy
  exact hbounded.trans (choiceWait_course_A_iff hm hd)

end SafeAgents.TwoRates
