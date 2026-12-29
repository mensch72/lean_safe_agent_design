import Trial.Rules.HierBits

/-!
# What an error of the robot's model does to a limit in bits and to one in hours

A limit on the loss of long-term power in bits hardly sees a short loss if much lies ahead; the same
limit in units of the present lack of power, that is in hours, sees it (`Trial/Rules/HierBits.lean`,
`Trial/Power/RampHours.lean`). This file says what that costs if the robot's model is only roughly
right (`notes/proposed-rule.md`, Section 9.11). Plain numbers: one choice, and for each action the
lack of power ahead.

* **`Present.model_near`**: if the costs of all actions, and the reference, are wrong by the same
  amount up to `e`, every chance is wrong at most by a factor `exp (± 2 b e)`. So an error that is
  the same for all actions has no influence.
* **`Present.bits_sturdy`**: if the lacks ahead are wrong at most by the factor `1 + ε`, the chances
  under a limit in bits are wrong at most by a factor that reads only `b`, `η` and `ε`, however much
  lies ahead.
* **`Present.hours_fooled`**: under a limit in hours the same relative error can turn a nearly sure
  choice into the opposite one, if enough lies ahead.
* **`Present.steady_uniform`**: this cannot be avoided. If what lies ahead in any case has no
  influence on the odds of two actions, and small relative errors change them only a little, then
  all odds are 1.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Present

variable {A : Type} {t : Finset A}

/-- How far two charges can drift apart if the costs behind them are wrong by at most `e`, also
relative to each other.

* `x`, `x'`, `h1`: the cost of one action beyond the reference,
    without and with the error (implicit)
* `y`, `y'`, `h2`: the same for another action (implicit)
* `h3`: the two errors differ by at most `e`
* `e`, `he`: a bound on the errors, not negative
* `b`, `hb`: the strength of the limit, not negative

The result is an inequality. -/
theorem charge_shift {x x' y y' b e : ℝ} (hb : 0 ≤ b) (h1 : x' - x ≤ e) (h2 : y - y' ≤ e)
    (h3 : x' - x - (y' - y) ≤ e) (he : 0 ≤ e) :
    b * max 0 x' - b * max 0 x - (b * max 0 y' - b * max 0 y) ≤ b * e := by
  have k : max 0 x' - max 0 x - (max 0 y' - max 0 y) ≤ e := by
    have k1 := le_max_left 0 x
    have k2 := le_max_right 0 x
    have k3 := le_max_left 0 y'
    have k4 := le_max_right 0 y'
    rcases le_total 0 x' with h5 | h5 <;> rcases le_total 0 y with h6 | h6
    · rw [max_eq_right h5, max_eq_right h6]; linarith
    · rw [max_eq_right h5, max_eq_left h6]; linarith
    · rw [max_eq_left h5, max_eq_right h6]; linarith
    · rw [max_eq_left h5, max_eq_left h6]; linarith
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left k hb)
  ring

/-- **An error that is the same for all actions has no influence,
    and other errors a bounded one**: if
all costs and the reference are wrong by the same amount up to `e`, every chance is wrong at most by
    a
factor `exp (± 2 b e)`.

* `A`: the actions (implicit)
* `t`, `a`, `ha`: the available actions, and one of them
* `w`: what speaks for an action apart from this limit (implicit)
* `c`, `c'`: the cost of each action by the model and in truth, for example in hours or in bits
  (implicit)
* `r`, `r'`: the reference by the model and in truth (implicit)
* `b`, `hb`: the strength of the limit, not negative
* `y`, `e`, `hc`, `hr`: the error that all have in common, and a bound on what differs from it

The result has two parts, a lower and an upper bound. -/
theorem model_near {w c c' : A → ℝ} {b e y r r' : ℝ} (hb : 0 ≤ b)
    (hc : ∀ a ∈ t, |c' a - c a - y| ≤ e) (hr : |r' - r - y| ≤ e) {a : A} (ha : a ∈ t) :
    Real.exp (-(b * (2 * e))) * (Real.exp (w a - b * max 0 (c a - r)) /
          ∑ k ∈ t, Real.exp (w k - b * max 0 (c k - r))) ≤
        Real.exp (w a - b * max 0 (c' a - r')) / ∑ k ∈ t, Real.exp (w k - b * max 0 (c' k - r')) ∧
      Real.exp (w a - b * max 0 (c' a - r')) / ∑ k ∈ t, Real.exp (w k - b * max 0 (c' k - r')) ≤
        Real.exp (b * (2 * e)) * (Real.exp (w a - b * max 0 (c a - r)) /
          ∑ k ∈ t, Real.exp (w k - b * max 0 (c k - r))) := by
  have h := soft_near (t := t) (w := fun k => w k - b * max 0 (c k - r))
    (z := fun k => b * max 0 (c' k - r') - b * max 0 (c k - r)) (ε := b * (2 * e))
    (fun a ha a' ha' => by
      have h1 := abs_le.1 (hc a ha)
      have h2 := abs_le.1 (hc a' ha')
      have h3 := abs_le.1 hr
      exact charge_shift hb (by linarith) (by linarith) (by linarith) (by linarith)) ha
  have e1 : ∀ k, w k - b * max 0 (c k - r) - (b * max 0 (c' k - r') - b * max 0 (c k - r)) =
      w k - b * max 0 (c' k - r') := fun k => by ring
  simp only [e1] at h
  exact h

/-- A relative error of a lack of power is a bounded error in bits.

* `η`, `hη`: the exponent of the level L, positive
* `ε`, `hε`: the relative error, not negative
* `x`, `x'`, `hx`, `hx'`: two lacks of power, positive numbers
* `h1`, `h2`: each of them is at most `1 + ε` times the other one

The result is an inequality. -/
theorem level_near {η ε x x' : ℝ} (hη : 0 < η) (hε : 0 ≤ ε) (hx : 0 < x) (hx' : 0 < x')
    (h1 : x' ≤ (1 + ε) * x) (h2 : x ≤ (1 + ε) * x') :
    |levelL η x' - levelL η x| ≤ Real.logb 2 (1 + ε) / η := by
  have h0 : 0 < 1 + ε := by linarith
  have k1 := Real.logb_le_logb_of_le one_lt_two hx' h1
  have k2 := Real.logb_le_logb_of_le one_lt_two hx h2
  rw [Real.logb_mul h0.ne' hx.ne'] at k1
  rw [Real.logb_mul h0.ne' hx'.ne'] at k2
  have e : levelL η x' - levelL η x = (Real.logb 2 x - Real.logb 2 x') / η := by
    unfold levelL
    ring
  rw [e, abs_le, ← neg_div]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hη.le,
    div_le_div_of_nonneg_right (by linarith) hη.le⟩

/-- **A limit in bits is sturdy**: if the lacks of power ahead are wrong at most by the factor `1 +
    ε`,
every chance is wrong at most by a factor that does not depend on how much lies ahead.

* `A`: the actions (implicit)
* `t`, `a`, `ha`: the available actions, and one of them
* `w`: what speaks for an action apart from this limit (implicit)
* `V`, `V'`, `hV`: the lack of power ahead of each action by the model and in truth,
  positive numbers;
  each is at most `1 + ε` times the other one
* `r`, `r'`, `hr`: the same for the reference, a lack of power, too
* `b`, `hb`: the strength of the limit, not negative
* `η`, `hη`: the exponent of the level L, positive
* `ε`, `hε`: the relative error, not negative

The result has two parts, a lower and an upper bound. -/
theorem bits_sturdy {w V V' : A → ℝ} {b η ε r r' : ℝ} (hb : 0 ≤ b) (hη : 0 < η) (hε : 0 ≤ ε)
    (hV : ∀ a ∈ t, 0 < V a ∧ 0 < V' a ∧ V' a ≤ (1 + ε) * V a ∧ V a ≤ (1 + ε) * V' a)
    (hr : 0 < r ∧ 0 < r' ∧ r' ≤ (1 + ε) * r ∧ r ≤ (1 + ε) * r') {a : A} (ha : a ∈ t) :
    Real.exp (-(b * (2 * (Real.logb 2 (1 + ε) / η)))) *
          (Real.exp (w a - b * max 0 (levelL η r - levelL η (V a))) /
            ∑ k ∈ t, Real.exp (w k - b * max 0 (levelL η r - levelL η (V k)))) ≤
        Real.exp (w a - b * max 0 (levelL η r' - levelL η (V' a))) /
          ∑ k ∈ t, Real.exp (w k - b * max 0 (levelL η r' - levelL η (V' k))) ∧
      Real.exp (w a - b * max 0 (levelL η r' - levelL η (V' a))) /
          ∑ k ∈ t, Real.exp (w k - b * max 0 (levelL η r' - levelL η (V' k))) ≤
        Real.exp (b * (2 * (Real.logb 2 (1 + ε) / η))) *
          (Real.exp (w a - b * max 0 (levelL η r - levelL η (V a))) /
            ∑ k ∈ t, Real.exp (w k - b * max 0 (levelL η r - levelL η (V k)))) := by
  have h := model_near (t := t) (w := w) (c := fun a => -levelL η (V a))
    (c' := fun a => -levelL η (V' a)) (r := -levelL η r) (r' := -levelL η r') (y := 0) hb
    (e := Real.logb 2 (1 + ε) / η) (fun a ha => by
      obtain ⟨h1, h2, h3, h4⟩ := hV a ha
      have h5 := level_near hη hε h1 h2 h3 h4
      rw [abs_sub_comm] at h5
      rwa [show -levelL η (V' a) - -levelL η (V a) - 0 = levelL η (V a) - levelL η (V' a) by ring])
    (by
      obtain ⟨h1, h2, h3, h4⟩ := hr
      have h5 := level_near hη hε h1 h2 h3 h4
      rw [abs_sub_comm] at h5
      rwa [show -levelL η r' - -levelL η r - 0 = levelL η r - levelL η r' by ring]) ha
  simp only [neg_sub_neg] at h
  exact h

/-- **A limit in hours can be fooled**: let the lacks ahead of two actions be `W` and `(1 + ε) W`,
    and
let the model confuse the two. If enough lies ahead, the action that is taken nearly surely by the
right numbers is nearly never taken by the wrong ones. The reference is the least lack ahead.

* `b`: the strength of the limit, per unit of time
* `u`: the present lack of power per unit of time
* `ε`, `hε`: the relative error, not negative
* `W`, `hW`: how much lies ahead, a positive number

The result has two parts: the chance of the first action with the right numbers is at least
`1 - x`, and with the wrong ones at most `x`, where `x = exp (-(b ε W/u))`. -/
theorem hours_fooled (b u : ℝ) {ε W : ℝ} (hε : 0 ≤ ε) (hW : 0 < W) :
    1 - Real.exp (-(b * (ε * W / u))) ≤
        Real.exp (-(b * (max 0 (W - W) / u))) / (Real.exp (-(b * (max 0 (W - W) / u))) +
          Real.exp (-(b * (max 0 ((1 + ε) * W - W) / u)))) ∧
      Real.exp (-(b * (max 0 ((1 + ε) * W - W) / u))) /
          (Real.exp (-(b * (max 0 ((1 + ε) * W - W) / u))) +
            Real.exp (-(b * (max 0 (W - W) / u)))) ≤ Real.exp (-(b * (ε * W / u))) := by
  have e1 : max 0 ((1 + ε) * W - W) = ε * W := by
    rw [show (1 + ε) * W - W = ε * W by ring, max_eq_right (mul_nonneg hε hW.le)]
  rw [e1, sub_self, max_self, zero_div, mul_zero, neg_zero, Real.exp_zero]
  generalize hx : Real.exp (-(b * (ε * W / u))) = x
  have h0 : 0 < x := hx ▸ Real.exp_pos _
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · exact div_le_self h0.le (by linarith)

/-- **No rule sees a short loss whatever lies ahead,
    and is sturdy against small relative errors**: if a
common summand of two costs has no influence on the odds of two actions, and small relative errors
of a cost change them only a little, all odds are 1.

* `O`: the odds of the first action against the second one, for their costs (implicit)
* `hadd`: what lies ahead in any case has no influence
* `hsame`: actions with equal costs are equally likely
* `hnear`: for each `δ` there is a relative error that changes the odds at most by `δ`
* `x`, `y`, `hx`, `hy`: the costs of two actions, positive numbers

The result is an equation. -/
theorem steady_uniform {O : ℝ → ℝ → ℝ}
    (hadd : ∀ x y z, 0 < x → 0 < y → 0 < z → O (x + z) (y + z) = O x y)
    (hsame : ∀ x, 0 < x → O x x = 1)
    (hnear : ∀ δ, 0 < δ → ∃ ε, 0 < ε ∧ ∀ x x' y, 0 < x → 0 < x' → 0 < y → x ≤ (1 + ε) * x' →
      x' ≤ (1 + ε) * x → |O x y - O x' y| ≤ δ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : O x y = 1 := by
  refine eq_of_abs_sub_le_all fun δ hδ => ?_
  obtain ⟨ε, hε, h⟩ := hnear δ hδ
  have h1 : 0 < |x - y| / ε + 1 := by positivity
  have h2 : |x - y| ≤ ε * (|x - y| / ε + 1) := by
    rw [mul_add, mul_div_cancel₀ _ hε.ne']
    linarith
  have h3 := abs_le.1 (le_refl |x - y|)
  have h4 := h (x + (|x - y| / ε + 1)) (y + (|x - y| / ε + 1)) (y + (|x - y| / ε + 1))
    (by linarith) (by linarith) (by linarith) (by nlinarith) (by nlinarith)
  rwa [hadd x y _ hx hy h1, hsame _ (by linarith)] at h4

end Present

end SafeAgents
