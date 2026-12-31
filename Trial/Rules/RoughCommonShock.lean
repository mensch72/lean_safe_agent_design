import Trial.Rules.RoughApart

/-!
# A common shock over an arbitrary finite number of steps

The state `(k, total)` has `k` steps left and `total` successes so far.  In the
model each step independently adds one with chance `1/2`.  In world `weak`, the
same Boolean is used at every step: the play is deterministic and adds one at
every step exactly when `weak = true`.

Thus the two worlds are right on average in every one-step law, and each
one-step discrepancy of the model's continuation value is `1/2`.  Nevertheless
`mean_square` below is exactly `n^2 / 4`, not `O(n)`.  This is the arbitrary-`n`
version of the `TwoBridges` phenomenon and shows why conditional mean-rightness
in `LatentApart` cannot be replaced by mean-rightness only after mixing.
-/

namespace SafeAgents.CommonShock

open Hierarchy Constrained Finset
open OpenHier (ended_iff back_edge endMean_move)
open Pile (One plain sit after_sit sit_ended sit_moves plain_ok plain_sound)

/-- A state is the number of steps left and the number of successes so far. -/
abbrev State := ℕ × ℕ

/-- The number of steps left. -/
def left (s : State) : ℕ := s.1

/-- A terminal state used as the waypoint of `Pile.plain`. -/
def dead : State := (0, 0)

/-- The initial state for an `n`-step play. -/
def start (n : ℕ) : State := (n, 0)

/-- Take one step, adding one success exactly when `weak` is true. -/
def advance (weak : Bool) (s : State) : State :=
  (s.1 - 1, s.2 + if weak then 1 else 0)

/-- Independent fair steps in the robot's model. -/
noncomputable def modelLaw (s : State) (_ : Unit) : Meas ℝ State :=
  (1 / 2 : ℝ) • Meas.pure (advance false s) +
    (1 / 2 : ℝ) • Meas.pure (advance true s)

/-- Deterministic steps under one common Boolean shock. -/
noncomputable def worldLaw (weak : Bool) (s : State) (_ : Unit) : Meas ℝ State :=
  Meas.pure (advance weak s)

/-- The independent-step model. -/
noncomputable def model : OpenHier Unit Unit Unit Unit (One State) :=
  plain dead left (fun _ => Finset.univ) modelLaw

/-- The world with one common shock. -/
noncomputable def world (weak : Bool) : OpenHier Unit Unit Unit Unit (One State) :=
  plain dead left (fun _ => Finset.univ) (worldLaw weak)

/-- The terminal number of successes. -/
def payoff (s : Sit Unit (One State)) : ℝ :=
  s.head?.elim 0 fun ix => (ix.2.2 : ℝ)

@[simp] theorem payoff_sit (s : State) : payoff (sit s) = (s.2 : ℝ) := by
  simp [payoff, sit]

theorem left_advance (weak : Bool) {s : State} (hs : left s ≠ 0) :
    left (advance weak s) < left s := by
  rcases s with ⟨k, total⟩
  simp only [left, advance] at *
  omega

@[simp] theorem advance_false_succ (k total : ℕ) :
    advance false (k + 1, total) = (k, total) := by
  simp [advance]

@[simp] theorem advance_true_succ (k total : ℕ) :
    advance true (k + 1, total) = (k, total + 1) := by
  simp [advance]

/-- The independent-step hierarchy is well formed. -/
theorem model_ok : model.Ok := by
  refine plain_ok rfl (fun _ _ => Finset.univ_nonempty) fun x hx a _ y hy => ?_
  have h1 : y = advance false x ∨ y = advance true x := by
    by_contra h
    push Not at h
    refine Finsupp.mem_support_iff.1 hy ?_
    rw [modelLaw, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Meas.pure, Meas.pure, Finsupp.single_apply, Finsupp.single_apply,
      ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2), smul_zero, add_zero]
  obtain rfl | rfl := h1
  · exact left_advance false hx
  · exact left_advance true hx

/-- Each common-shock world is well formed. -/
theorem world_ok (weak : Bool) : (world weak).Ok := by
  refine plain_ok rfl (fun _ _ => Finset.univ_nonempty) fun x hx a _ y hy => ?_
  have h1 : y = advance weak x := by
    by_contra h
    refine Finsupp.mem_support_iff.1 hy ?_
    rw [worldLaw, Meas.pure, Finsupp.single_apply, ite_eq_right (Ne.symm h)]
  exact h1 ▸ left_advance weak hx

/-- The fair two-point law is a probability law. -/
theorem modelLaw_prob (s : State) (a : Unit) : Meas.IsProb (modelLaw s a) := by
  constructor
  · intro y
    change 0 ≤ (((1 / 2 : ℝ) • Meas.pure (advance false s) +
      (1 / 2 : ℝ) • Meas.pure (advance true s) : Meas ℝ State)) y
    rw [Finsupp.add_apply]
    apply add_nonneg
    · rw [Finsupp.smul_apply]
      exact smul_nonneg (by norm_num) ((Meas.isProb_pure (K := ℝ) _).1 y)
    · rw [Finsupp.smul_apply]
      exact smul_nonneg (by norm_num) ((Meas.isProb_pure (K := ℝ) _).1 y)
  · rw [Meas.mass_eq_expect]
    simp only [modelLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
    norm_num

/-- A deterministic world law is a probability law. -/
theorem worldLaw_prob (weak : Bool) (s : State) (a : Unit) :
    Meas.IsProb (worldLaw weak s a) := by
  exact Meas.isProb_pure _

/-- The independent-step hierarchy has laws of chances. -/
theorem model_sound : model.Sound := by
  apply plain_sound
  intro x _ a _
  exact modelLaw_prob x a

/-- Each common-shock world has laws of chances. -/
theorem world_sound (weak : Bool) : (world weak).Sound := by
  apply plain_sound
  intro x _ a _
  exact worldLaw_prob weak x a

/-- **Every one-step law is right on average over the two common-shock worlds.** -/
theorem right_on_average (f : Sit Unit (One State) → ℝ) (s : State) :
    1 / 2 * (world false).after f (sit s) () +
        1 / 2 * (world true).after f (sit s) () =
      model.after f (sit s) () := by
  have h1 : ∀ weak, (world weak).after f (sit s) () = f (sit (advance weak s)) :=
    fun weak => (after_sit _ _ _).trans (Meas.expect_pure _ _)
  have h2 : model.after f (sit s) () =
      1 / 2 * f (sit (advance false s)) + 1 / 2 * f (sit (advance true s)) := by
    refine (after_sit _ _ _).trans ?_
    rw [modelLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
      Meas.expect_pure, Meas.expect_pure, smul_eq_mul, smul_eq_mul]
  rw [h1, h1, h2]

/-- One-step recursion for the terminal mean in any such plain hierarchy. -/
theorem value_step {law : State → Unit → Meas ℝ State}
    (hN : (plain dead left (fun _ => (Finset.univ : Finset Unit)) law).Ok)
    {p : Sit Unit (One State) → Unit → ℝ} (hp : ∀ s, p s () = 1) (s : State) :
    (plain dead left (fun _ => (Finset.univ : Finset Unit)) law).endMean payoff p
        (sit s) = if left s = 0 then payoff (sit s) else
      Meas.expect (law s ()) fun y =>
        (plain dead left (fun _ => (Finset.univ : Finset Unit)) law).endMean payoff p
          (sit y) := by
  split_ifs with h
  · have h1 := ended_iff.1 (sit_ended (dead := dead) (left := left)
      (menu := fun _ => (Finset.univ : Finset Unit)) (law := law) h)
    unfold OpenHier.endMean
    exact back_edge payoff _ p h1.1 h1.2
  · refine (endMean_move hN _ _ (sit_moves h)).trans ?_
    show ∑ a ∈ (Finset.univ : Finset Unit), _ = _
    rw [Fintype.sum_unique]
    refine (congrArg₂ (· * ·) (hp _) (after_sit _ _ _)).trans (one_mul _)

/-- The model's continuation value is the current total plus half the number
of steps left. -/
theorem model_value {p : Sit Unit (One State) → Unit → ℝ} (hp : ∀ s, p s () = 1)
    (k total : ℕ) :
    model.endMean payoff p (sit (k, total)) = (total : ℝ) + (k : ℝ) / 2 := by
  unfold model at *
  induction k generalizing total with
  | zero =>
      have h := value_step model_ok hp (0, total)
      rw [ite_eq_left (by rfl : left (0, total) = 0)] at h
      rw [h]
      simp
  | succ k ih =>
      have h := value_step model_ok hp (k + 1, total)
      rw [ite_eq_right (by simp [left] : ¬left (k + 1, total) = 0)] at h
      rw [h]
      change Meas.expect (modelLaw (k + 1, total) ()) _ = _
      rw [modelLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul]
      simp only [Meas.expect_pure, smul_eq_mul, advance_false_succ, advance_true_succ]
      rw [ih total, ih (total + 1)]
      push_cast
      ring

/-- In world `weak`, the continuation value is the current total plus one per
remaining step exactly when `weak` is true. -/
theorem world_value {p : Sit Unit (One State) → Unit → ℝ} (hp : ∀ s, p s () = 1)
    (weak : Bool) (k total : ℕ) :
    (world weak).endMean payoff p (sit (k, total)) =
      (total : ℝ) + if weak then (k : ℝ) else 0 := by
  unfold world at *
  induction k generalizing total with
  | zero =>
      have h := value_step (world_ok weak) hp (0, total)
      rw [ite_eq_left (by rfl : left (0, total) = 0)] at h
      rw [h]
      simp
  | succ k ih =>
      have h := value_step (world_ok weak) hp (k + 1, total)
      rw [ite_eq_right (by simp [left] : ¬left (k + 1, total) = 0)] at h
      rw [h]
      change Meas.expect (worldLaw weak (k + 1, total) ()) _ = _
      rw [worldLaw, Meas.expect_pure]
      cases weak with
      | false =>
          rw [advance_false_succ, ih total]
          simp
      | true =>
          rw [advance_true_succ, ih (total + 1)]
          simp only [ite_true]
          push_cast
          ring

/-- **Each actual step changes the model's continuation value by at most `1/2`.**
This is the per-step bound that would give `n * (1/2)^2` under independent
errors.  Here the same shock is used at every step, so that independence
assumption is false. -/
theorem step_discrepancy {p : Sit Unit (One State) → Unit → ℝ} (hp : ∀ s, p s () = 1)
    (weak : Bool) {s : State} (hs : left s ≠ 0) :
    |Meas.expect (worldLaw weak s ()) (fun y => model.endMean payoff p (sit y)) -
      Meas.expect (modelLaw s ()) (fun y => model.endMean payoff p (sit y))| ≤ 1 / 2 := by
  have hworld : Meas.expect (worldLaw weak s ()) (fun y => model.endMean payoff p (sit y)) =
      model.endMean payoff p (sit (advance weak s)) := by
    rw [worldLaw, Meas.expect_pure]
  have hmodel : Meas.expect (modelLaw s ()) (fun y => model.endMean payoff p (sit y)) =
      1 / 2 * model.endMean payoff p (sit (advance false s)) +
        1 / 2 * model.endMean payoff p (sit (advance true s)) := by
    rw [modelLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
      Meas.expect_pure, Meas.expect_pure, smul_eq_mul, smul_eq_mul]
  rw [hworld, hmodel]
  rcases s with ⟨k, total⟩
  cases k with
  | zero => simp [left] at hs
  | succ k =>
      cases weak with
      | false =>
          simp only [advance_false_succ, advance_true_succ, model_value hp]
          push_cast
          ring_nf
          norm_num
      | true =>
          simp only [advance_false_succ, advance_true_succ, model_value hp]
          push_cast
          ring_nf
          norm_num

/-- **The common shock has mean square exactly `n^2 / 4`.**  The two terminal
errors from the independent model are `-n/2` and `n/2`, each with weight `1/2`.
Thus unconditional one-step mean-rightness and the constant step bound do not
give the independent `O(n)` mean-square bound. -/
theorem mean_square {p : Sit Unit (One State) → Unit → ℝ} (hp : ∀ s, p s () = 1)
    (n : ℕ) :
    1 / 2 * ((world false).endMean payoff p (sit (start n)) -
        model.endMean payoff p (sit (start n))) ^ 2 +
      1 / 2 * ((world true).endMean payoff p (sit (start n)) -
        model.endMean payoff p (sit (start n))) ^ 2 = (n : ℝ) ^ 2 / 4 := by
  simp only [start, model_value hp, world_value hp]
  norm_num
  ring

/-- At excess `a = n/2`, exactly one of the two equally likely worlds exceeds
the model: the all-true world.  Hence the mixed chance is exactly `1/2`. -/
theorem rare_at_half {p : Sit Unit (One State) → Unit → ℝ} (hp : ∀ s, p s () = 1)
    {n : ℕ} (hn : 0 < n) :
    1 / 2 * (if model.endMean payoff p (sit (start n)) + (n : ℝ) / 2 ≤
        (world false).endMean payoff p (sit (start n)) then 1 else 0) +
      1 / 2 * (if model.endMean payoff p (sit (start n)) + (n : ℝ) / 2 ≤
        (world true).endMean payoff p (sit (start n)) then 1 else 0) = 1 / 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm : model.endMean payoff p (sit (start n)) = (n : ℝ) / 2 := by
    change model.endMean payoff p (sit (n, 0)) = _
    rw [model_value hp]
    norm_num
  have hf : (world false).endMean payoff p (sit (start n)) = 0 := by
    change (world false).endMean payoff p (sit (n, 0)) = _
    rw [world_value hp]
    norm_num
  have ht : (world true).endMean payoff p (sit (start n)) = (n : ℝ) := by
    change (world true).endMean payoff p (sit (n, 0)) = _
    rw [world_value hp]
    norm_num
  simp only [hm, hf, ht]
  have hfalse : ¬((n : ℝ) / 2 + (n : ℝ) / 2 ≤ 0) := by linarith
  have htrue : (n : ℝ) / 2 + (n : ℝ) / 2 ≤ (n : ℝ) := by linarith
  rw [ite_eq_right hfalse, ite_eq_left htrue]

/-- The independent bound with step bound `c = 1/2` and excess `a = n/2`
simplifies exactly to `1/n`. -/
theorem independent_bound_at_half {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (1 / 2 : ℝ) ^ 2 / ((n : ℝ) / 2) ^ 2 = 1 / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hnR]

/-- **Sharp comparison:** at `a = n/2`, the common-shock chance is `1/2`,
whereas the bound obtained by pretending the steps are independent is `1/n`.
For every `n > 2`, that independent bound is strictly smaller than `1/2`. -/
theorem rare_beats_independent {p : Sit Unit (One State) → Unit → ℝ}
    (hp : ∀ s, p s () = 1) {n : ℕ} (hn : 2 < n) :
    (1 / 2 * (if model.endMean payoff p (sit (start n)) + (n : ℝ) / 2 ≤
        (world false).endMean payoff p (sit (start n)) then 1 else 0) +
      1 / 2 * (if model.endMean payoff p (sit (start n)) + (n : ℝ) / 2 ≤
        (world true).endMean payoff p (sit (start n)) then 1 else 0) = 1 / 2) ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ 2 / ((n : ℝ) / 2) ^ 2 < 1 / 2 := by
  have hn0 : 0 < n := by omega
  refine ⟨rare_at_half hp hn0, ?_⟩
  rw [independent_bound_at_half hn0]
  have hnR : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [div_lt_iff₀ hnpos]
  linarith

/-- The independent mean-square allowance `n * (1/2)^2` is strictly below the
actual common-shock mean square `n^2 / 4` for every `n > 1`. -/
theorem independent_square_too_small {n : ℕ} (hn : 1 < n) :
    (n : ℝ) * (1 / 2 : ℝ) ^ 2 < (n : ℝ) ^ 2 / 4 := by
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nlinarith

end SafeAgents.CommonShock
