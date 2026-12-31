import Trial.Rules.RoughApart

/-!
# History-dependent errors with conditional mean zero

The kernel below may depend on the whole past.  Thus successive errors can be arbitrarily
dependent; the hypothesis is that each new error is right on average *conditional on that past*.
The accumulated error nevertheless has the same `n * c²` mean-square bound as in the independent
case.
-/

namespace SafeAgents.Events.HistoryErrors

open SafeAgents

variable {α : Type}

/-- The law of an `n`-step history.  A new outcome is prepended to the past, so the head of the
list is the latest outcome.  The kernel can use the entire past. -/
noncomputable def historyLaw (k : List α → Meas ℝ α) : ℕ → Meas ℝ (List α)
  | 0 => Meas.pure []
  | n + 1 => Meas.bind (historyLaw k n) fun past =>
      Meas.map (fun x => x :: past) (k past)

/-- The sum of the increments along a history.  At a transition from `past` to `x :: past`, the
increment is `d past x`. -/
def accumulated (d : List α → α → ℝ) : List α → ℝ
  | [] => 0
  | x :: past => accumulated d past + d past x

/-- Errors which may hang together through the past, but are conditionally right on average.
There is deliberately no independence assumption. -/
structure ConditionalErrors (k : List α → Meas ℝ α) (d : List α → α → ℝ) (c : ℝ) : Prop where
  /-- Every history has a probability law for its next outcome. -/
  prob : ∀ past, Meas.IsProb (k past)
  /-- The next increment has mean zero given the whole past. -/
  mean : ∀ past, Meas.expect (k past) (d past) = 0
  /-- Every possible next increment has absolute value at most `c`. -/
  bound : ∀ past x, x ∈ (k past).support → |d past x| ≤ c

variable {k : List α → Meas ℝ α} {d : List α → α → ℝ} {c : ℝ}

/-- Every finite history law is a probability law. -/
theorem historyLaw_isProb (h : ConditionalErrors k d c) (n : ℕ) :
    Meas.IsProb (historyLaw k n) := by
  induction n with
  | zero => exact Meas.isProb_pure []
  | succ n ih =>
    rw [historyLaw]
    exact ih.bind fun past _ => (h.prob past).map _

/-- One step of the history law, written as an iterated expectation. -/
theorem expect_historyLaw_succ (n : ℕ) (f : List α → ℝ) :
    Meas.expect (historyLaw k (n + 1)) f =
      Meas.expect (historyLaw k n) (fun past =>
        Meas.expect (k past) (fun x => f (x :: past))) := by
  rw [historyLaw, Meas.expect_bind]
  apply Meas.expect_congr
  intro past _
  rw [Meas.expect_map]

@[simp] theorem accumulated_cons (x : α) (past : List α) :
    accumulated d (x :: past) = accumulated d past + d past x := rfl

/-- Conditional mean zero removes the cross term in one step of the square. -/
theorem expect_square_cons (h : ConditionalErrors k d c) (past : List α) :
    Meas.expect (k past) (fun x => (accumulated d (x :: past)) ^ 2) =
      (accumulated d past) ^ 2 + Meas.expect (k past) (fun x => (d past x) ^ 2) := by
  have hfun : (fun x => (accumulated d (x :: past)) ^ 2) =
      (fun x => (accumulated d past) ^ 2 + (2 * accumulated d past) * d past x +
        (d past x) ^ 2) := by
    funext x
    simp only [accumulated_cons]
    ring
  rw [hfun, Meas.expect_add_fun, Meas.expect_add_fun, expect_mul_left,
    compound_expect_const, (h.prob past).2, h.mean past]
  ring

/-- The accumulated error has mean zero, even though its increments may be dependent. -/
theorem mean_accumulated (h : ConditionalErrors k d c) (n : ℕ) :
    Meas.expect (historyLaw k n) (accumulated d) = 0 := by
  induction n with
  | zero => simp [historyLaw, accumulated]
  | succ n ih =>
    rw [expect_historyLaw_succ]
    have hstep : ∀ past ∈ (historyLaw k n).support,
        Meas.expect (k past) (fun x => accumulated d (x :: past)) = accumulated d past := by
      intro past _
      simp only [accumulated_cons]
      rw [Meas.expect_add_fun, compound_expect_const, (h.prob past).2, h.mean past]
      ring
    rw [Meas.expect_congr hstep]
    exact ih

/-- **Dependent but conditionally mean-right errors still have the independent mean-square
bound.**  No independence assumption is used: `k past` may depend on all of `past`. -/
theorem square_accumulated (h : ConditionalErrors k d c) (n : ℕ) :
    Meas.expect (historyLaw k n) (fun past => (accumulated d past) ^ 2) ≤
      (n : ℝ) * c ^ 2 := by
  induction n with
  | zero => simp [historyLaw, accumulated]
  | succ n ih =>
    have hstep : ∀ past ∈ (historyLaw k n).support,
        Meas.expect (k past) (fun x => (accumulated d (x :: past)) ^ 2) ≤
          (accumulated d past) ^ 2 + c ^ 2 := by
      intro past _
      rw [expect_square_cons h past]
      have hbound : Meas.expect (k past) (fun x => (d past x) ^ 2) ≤ c ^ 2 := by
        calc
          Meas.expect (k past) (fun x => (d past x) ^ 2) ≤
              Meas.expect (k past) (fun _ => c ^ 2) := by
            apply Meas.expect_mono (h.prob past).1
            intro x hx
            exact sq_le_sq' (abs_le.1 (h.bound past x hx)).1 (abs_le.1 (h.bound past x hx)).2
          _ = c ^ 2 := by rw [compound_expect_const, (h.prob past).2, mul_one]
      linarith
    calc
      Meas.expect (historyLaw k (n + 1)) (fun past => (accumulated d past) ^ 2) =
          Meas.expect (historyLaw k n) (fun past =>
            Meas.expect (k past) (fun x => (accumulated d (x :: past)) ^ 2)) :=
        expect_historyLaw_succ n _
      _ ≤ Meas.expect (historyLaw k n) (fun past => (accumulated d past) ^ 2 + c ^ 2) :=
        Meas.expect_mono (historyLaw_isProb h n).1 hstep
      _ = Meas.expect (historyLaw k n) (fun past => (accumulated d past) ^ 2) + c ^ 2 := by
        rw [Meas.expect_add_fun, compound_expect_const, (historyLaw_isProb h n).2, mul_one]
      _ ≤ (n : ℝ) * c ^ 2 + c ^ 2 := add_le_add ih (le_refl _)
      _ = ((n + 1 : ℕ) : ℝ) * c ^ 2 := by push_cast; ring

/-- The mean-square bound is exact when every conditional increment has second moment `c²`.
In particular, fair bounded signs attain the bound; no independence is needed for the identity. -/
theorem square_accumulated_eq (h : ConditionalErrors k d c)
    (hsecond : ∀ past, Meas.expect (k past) (fun x => (d past x) ^ 2) = c ^ 2) (n : ℕ) :
    Meas.expect (historyLaw k n) (fun past => (accumulated d past) ^ 2) =
      (n : ℝ) * c ^ 2 := by
  induction n with
  | zero => simp [historyLaw, accumulated]
  | succ n ih =>
    calc
      Meas.expect (historyLaw k (n + 1)) (fun past => (accumulated d past) ^ 2) =
          Meas.expect (historyLaw k n) (fun past =>
            Meas.expect (k past) (fun x => (accumulated d (x :: past)) ^ 2)) :=
        expect_historyLaw_succ n _
      _ = Meas.expect (historyLaw k n) (fun past => (accumulated d past) ^ 2 + c ^ 2) := by
        apply Meas.expect_congr
        intro past _
        rw [expect_square_cons h past, hsecond past]
      _ = Meas.expect (historyLaw k n) (fun past => (accumulated d past) ^ 2) + c ^ 2 := by
        rw [Meas.expect_add_fun, compound_expect_const, (historyLaw_isProb h n).2, mul_one]
      _ = (n : ℝ) * c ^ 2 + c ^ 2 := by rw [ih]
      _ = ((n + 1 : ℕ) : ℝ) * c ^ 2 := by push_cast; ring

/-- **A large accumulated error is rare**, with the same Chebyshev bound as for independent
errors, despite arbitrary history dependence. -/
theorem rare_accumulated (h : ConditionalErrors k d c) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Meas.expect (historyLaw k n) (fun past => if a ≤ accumulated d past then 1 else 0) ≤
      (n : ℝ) * c ^ 2 / a ^ 2 := by
  have hsquare := square_accumulated h n
  have hpoint : ∀ past ∈ (historyLaw k n).support,
      (if a ≤ accumulated d past then (1 : ℝ) else 0) ≤
        (a ^ 2)⁻¹ * (accumulated d past) ^ 2 := by
    intro past _
    split_ifs with hpast
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le hpast 2
    · positivity
  have hmon := Meas.expect_mono (historyLaw_isProb h n).1 hpoint
  rw [expect_mul_left] at hmon
  refine hmon.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsquare (by positivity)

/-- A fair Boolean law, used for concrete witnesses below. -/
noncomputable def fairBool : Meas ℝ Bool :=
  (1 / 2 : ℝ) • Meas.pure false + (1 / 2 : ℝ) • Meas.pure true

/-- The two signs represented by a Boolean. -/
def signedBool (b : Bool) : ℝ := if b then 1 else -1

theorem fairBool_isProb : Meas.IsProb fairBool := by
  constructor
  · rw [Meas.nonNeg_iff]
    intro b
    cases b <;> simp [fairBool, Meas.pure]
  · rw [Meas.mass_eq_expect]
    simp [fairBool, Meas.expect_add, Meas.expect_smul, smul_eq_mul]
    norm_num

theorem fairBool_mean : Meas.expect fairBool signedBool = 0 := by
  simp [fairBool, signedBool, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

theorem fairBool_second : Meas.expect fairBool (fun b => (signedBool b) ^ 2) = 1 := by
  simp [fairBool, signedBool, Meas.expect_add, Meas.expect_smul, smul_eq_mul]
  norm_num

/-- Fair signs satisfy the conditional-error hypotheses with `c = 1`. -/
theorem fairSignErrors : ConditionalErrors (fun _ : List Bool => fairBool)
    (fun _ => signedBool) 1 where
  prob _ := fairBool_isProb
  mean _ := fairBool_mean
  bound _ x _ := by cases x <;> norm_num [signedBool]

/-- Fair signs attain the mean-square bound exactly. -/
theorem fairSign_square (n : ℕ) :
    Meas.expect (historyLaw (fun _ : List Bool => fairBool) n)
      (fun past => (accumulated (fun _ => signedBool) past) ^ 2) = (n : ℝ) := by
  have h := square_accumulated_eq fairSignErrors
    (fun past => by simpa using fairBool_second) n
  simpa using h

/-- A predictable scale which changes after a latest `true` outcome. -/
def scaleAfterTrue (past : List Bool) : ℝ :=
  if past.head? = some true then 2 else 1

/-- Signs whose scale depends on the past; the next Boolean law itself remains fair. -/
def dependentSigned (past : List Bool) (b : Bool) : ℝ :=
  scaleAfterTrue past * signedBool b

theorem dependentSigned_mean (past : List Bool) :
    Meas.expect fairBool (dependentSigned past) = 0 := by
  unfold dependentSigned
  rw [expect_mul_left, fairBool_mean, mul_zero]

theorem dependentSigned_second (past : List Bool) :
    Meas.expect fairBool (fun b => (dependentSigned past b) ^ 2) =
      (scaleAfterTrue past) ^ 2 := by
  have hfun : (fun b => (dependentSigned past b) ^ 2) =
      (fun b => (scaleAfterTrue past) ^ 2 * (signedBool b) ^ 2) := by
    funext b
    unfold dependentSigned
    ring
  rw [hfun, expect_mul_left, fairBool_second, mul_one]

theorem dependentSigned_bound (past : List Bool) (b : Bool) :
    |dependentSigned past b| ≤ 2 := by
  cases past with
  | nil => cases b <;> norm_num [dependentSigned, scaleAfterTrue, signedBool]
  | cons head tail =>
    cases head <;> cases b <;> norm_num [dependentSigned, scaleAfterTrue, signedBool]

/-- This is a genuinely history-dependent instance: its conditional second moment changes from
`1` to `4`, while every conditional mean remains zero. -/
theorem dependentErrors : ConditionalErrors (fun _ : List Bool => fairBool) dependentSigned 2 where
  prob _ := fairBool_isProb
  mean := dependentSigned_mean
  bound past x _ := dependentSigned_bound past x

theorem dependent_second_moments :
    Meas.expect fairBool (fun b => (dependentSigned [] b) ^ 2) = 1 ∧
      Meas.expect fairBool (fun b => (dependentSigned [true] b) ^ 2) = 4 := by
  constructor <;> rw [dependentSigned_second] <;> norm_num [scaleAfterTrue]

/-- The general bound applies to the dependent example, with `c = 2`. -/
theorem dependentSquare (n : ℕ) :
    Meas.expect (historyLaw (fun _ : List Bool => fairBool) n)
      (fun past => (accumulated dependentSigned past) ^ 2) ≤ (n : ℝ) * 2 ^ 2 :=
  square_accumulated dependentErrors n

end SafeAgents.Events.HistoryErrors
