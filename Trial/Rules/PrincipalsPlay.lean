import Trial.Rules.PrincipalsSay
import SafeAgents.Models.Basics

/-!
# A robot that helps several persons over a whole play

`Principals.lean` and the files after it look at one choice of the robot. Here the robot chooses
again and again. A play is a finite tree (`Course`): the robot chooses, or chance and the persons do
something with known probabilities, or the play ends. Each person `i` has said how good each end is
(`x i`, the reported values); `α i` is the strength with which the robot follows the person, and `w
i` is the person's weight.

* `alone α y T u`: the robot helps one person with the values `y`. In each choice an action has a
  probability proportional to `exp(α q)`, where `q` is the mean of `y` at the end of the play, given
  how the robot goes on after this action. The number is the mean of `u` at the end.
* `lotOnce`: one lot before the play decides whom the robot helps in the whole play; the weights are
  the chances.
* `lotEach`: a new lot in every choice. Everybody's values are computed for the behaviour that
  results.
* `oneSum`: the robot follows the sum of the values of all persons, each times the strength.
* `best u T`: the most that the robot can do for `u`.

**One lot before the play.** Whatever person `i` says, the mean at the end of a number between 0 and
1, hence the probability of each event, changes by at most `w i` (`once_say`). Person `i` gets at
least the share `w i` of what the person would get if the robot helped nobody else, counted from a
lower bound of the values (`once_share`). A report that differs from the true values gains person
`i` at most `w i` times the difference of `best` and `alone` (`once_gain`);
`PrincipalsPlayGain.lean` bounds this difference. The robot does not have to draw a lot and keep it:
it behaves in the same way if it draws a lot in every choice and changes the chances by Bayes' rule
after what it has done (`once_robot`).

`PrincipalsPlayShare.lean` compares this with ways to help that do not remember what has been done.

Definitions: `Course`, `Course.Ok`, `Course.soft`, `Course.alone`, `Course.lotOnce`,
`Course.lotEach`, `Course.oneSum`, `Course.best`.
-/

namespace SafeAgents.Constrained

open Finset

/-- **a play**: a finite tree of choices of the robot and of events with known probabilities. What
the persons do belongs to the events.

* `Ω`: the ends of the play

The result is a type. -/
inductive Course (Ω : Type) : Type
  /-- the play has ended.

  * `ω`: the end that has been reached -/
  | done (ω : Ω) : Course Ω
  /-- the robot chooses an action.

  * `n`: one less than the number of actions
  * `next`: the rest of the play after each action -/
  | robot (n : ℕ) (next : Fin (n + 1) → Course Ω) : Course Ω
  /-- something happens with known probabilities.

  * `n`: one less than the number of events
  * `p`: the probability of each event
  * `next`: the rest of the play after each event -/
  | chance (n : ℕ) (p : Fin (n + 1) → ℝ) (next : Fin (n + 1) → Course Ω) : Course Ω

namespace Course

variable {Ω I : Type}

/-- the probabilities of the events in the play are laws.

* `Ω`: the ends of the play (implicit)

The result is a proposition about a play. -/
def Ok : Course Ω → Prop
  | done _ => True
  | robot _ next => ∀ k, (next k).Ok
  | chance _ p next => IsLaw p ∧ ∀ k, (next k).Ok

/-- **the soft choice of the robot**: an action has a probability proportional to `exp(α q)`.

* `α`: the strength
* `n`: one less than the number of actions (implicit)
* `q`: the value of each action
* `k`: the action

The result is a number, the probability of the action `k`. -/
noncomputable def soft (α : ℝ) {n : ℕ} (q : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  Real.exp (α * q k) / ∑ j, Real.exp (α * q j)

/-- **the robot helps one person in the whole play**: in each choice an action has a probability
proportional to `exp(α q)`, where `q` is the mean of `y` at the end, given how the robot goes on.

* `Ω`: the ends of the play (implicit)
* `α`: the strength
* `y`: the values of the person

The result: for a play and a number `u` for each end, the mean of `u` at the end. -/
noncomputable def alone (α : ℝ) (y : Ω → ℝ) : Course Ω → (Ω → ℝ) → ℝ
  | done ω, u => u ω
  | robot _ next, u =>
      ∑ k, soft α (fun j => alone α y (next j) y) k * alone α y (next k) u
  | chance _ p next, u => ∑ k, p k * alone α y (next k) u

/-- **one lot before the play** decides whom the robot helps in the whole play.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person, the chance that the lot falls on the person
* `x`: the reported values of each person
* `T`: the play
* `u`: a number for each end

The result is the mean of `u` at the end. -/
noncomputable def lotOnce [Fintype I] (α w : I → ℝ) (x : I → Ω → ℝ) (T : Course Ω)
    (u : Ω → ℝ) : ℝ := ∑ i, w i * alone (α i) (x i) T u

/-- **a new lot in every choice** decides whom the robot helps in this choice. What an action is
worth for a person is computed for the behaviour that really follows, with the lots of the later
choices.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person, the chance that a lot falls on the person
* `x`: the reported values of each person

The result: for a play and a number `u` for each end, the mean of `u` at the end. -/
noncomputable def lotEach [Fintype I] (α w : I → ℝ) (x : I → Ω → ℝ) : Course Ω → (Ω → ℝ) → ℝ
  | done ω, u => u ω
  | robot _ next, u =>
      ∑ k, (∑ i, w i * soft (α i) (fun j => lotEach α w x (next j) (x i)) k) *
        lotEach α w x (next k) u
  | chance _ p next, u => ∑ k, p k * lotEach α w x (next k) u

/-- **the robot follows one sum**: in each choice an action has a probability proportional to `exp`
of the sum of all persons' values of the action, each times the strength.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `x`: the reported values of each person

The result: for a play and a number `u` for each end, the mean of `u` at the end. -/
noncomputable def oneSum [Fintype I] (α : I → ℝ) (x : I → Ω → ℝ) : Course Ω → (Ω → ℝ) → ℝ
  | done ω, u => u ω
  | robot _ next, u =>
      ∑ k, soft 1 (fun j => ∑ i, α i * oneSum α x (next j) (x i)) k * oneSum α x (next k) u
  | chance _ p next, u => ∑ k, p k * oneSum α x (next k) u

/-- **the most that the robot can do for `u`**: the greatest mean of `u` at the end that any
behaviour of the robot gives.

* `Ω`: the ends of the play (implicit)
* `u`: a number for each end

The result is a number for each play. -/
noncomputable def best (u : Ω → ℝ) : Course Ω → ℝ
  | done ω => u ω
  | robot _ next => univ.sup' univ_nonempty fun k => best u (next k)
  | chance _ p next => ∑ k, p k * best u (next k)

/-- the probabilities of the soft choice are a law.

* `α`: the strength
* `n`: one less than the number of actions (implicit)
* `q`: the value of each action

The result is the property. -/
theorem soft_law (α : ℝ) {n : ℕ} (q : Fin (n + 1) → ℝ) : IsLaw (soft α q) := by
  have hZ : 0 < ∑ j, Real.exp (α * q j) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  refine ⟨fun k => (div_pos (Real.exp_pos _) hZ).le, ?_⟩
  simp only [soft]
  rw [← sum_div, div_self hZ.ne']

/-- each action has a positive probability in the soft choice.

* `α`: the strength
* `n`: one less than the number of actions (implicit)
* `q`: the value of each action
* `k`: the action

The result is the inequality. -/
theorem soft_pos (α : ℝ) {n : ℕ} (q : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : 0 < soft α q k :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

/-- a mean of numbers between two bounds is between these bounds.

* `hp`, `hq`: `IsLaw p`; `∀ (k : Fin (n + 1)), m ≤ q k ∧ q k ≤ b`
* `n`: one less than the number of cases (implicit)
* `p`: the probabilities (implicit), with `hp`: a law
* `q`: the numbers (implicit), with `hq`: between the bounds
* `m`: the lower bound (implicit)
* `b`: the upper bound (implicit)

The result: the two inequalities. -/
theorem mean_between {n : ℕ} {p q : Fin (n + 1) → ℝ} (hp : IsLaw p) {m b : ℝ}
    (hq : ∀ k, m ≤ q k ∧ q k ≤ b) : m ≤ ∑ k, p k * q k ∧ ∑ k, p k * q k ≤ b := by
  constructor
  · calc m = ∑ k, p k * m := by rw [← sum_mul, hp.2, one_mul]
      _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hq k).1 (hp.1 k)
  · calc ∑ k, p k * q k ≤ ∑ k, p k * b :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hq k).2 (hp.1 k)
      _ = b := by rw [← sum_mul, hp.2, one_mul]

/-- if the robot helps one person, the mean of `u` is between any bounds of `u`.

* `hu`: `∀ (ω : Ω), m ≤ u ω ∧ u ω ≤ b`
* `Ω`: the ends of the play (implicit)
* `α`: the strength (implicit)
* `y`: the values of the person (implicit)
* `u`: a number for each end (implicit), with `hu`: between the bounds
* `m`: the lower bound (implicit)
* `b`: the upper bound (implicit)
* `T`: the play (implicit); its probabilities have to be laws

The result: the two inequalities. -/
theorem alone_between {α : ℝ} {y u : Ω → ℝ} {m b : ℝ} (hu : ∀ ω, m ≤ u ω ∧ u ω ≤ b) :
    ∀ {T : Course Ω}, T.Ok → m ≤ alone α y T u ∧ alone α y T u ≤ b
  | done ω, _ => hu ω
  | robot _ _, h => mean_between (soft_law _ _) fun k => alone_between hu (h k)
  | chance _ _ _, h => mean_between h.1 fun k => alone_between hu (h.2 k)

/-- if the robot helps one person, the mean of `u` is not below a lower bound of `u`.

* `hu`: `∀ (ω : Ω), m ≤ u ω`
* `Ω`: the ends of the play (implicit)
* `α`: the strength (implicit)
* `y`: the values of the person (implicit)
* `u`: a number for each end (implicit), with `hu`: at least `m`
* `m`: the lower bound (implicit)
* `T`: the play (implicit); its probabilities have to be laws

The result is the inequality. -/
theorem le_alone {α : ℝ} {y u : Ω → ℝ} {m : ℝ} (hu : ∀ ω, m ≤ u ω) :
    ∀ {T : Course Ω}, T.Ok → m ≤ alone α y T u
  | done ω, _ => hu ω
  | robot n next, h => by
      have hp := soft_law α (fun j => alone α y (next j) y)
      calc m = ∑ k, soft α (fun j => alone α y (next j) y) k * m := by
            rw [← sum_mul, hp.2, one_mul]
        _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_alone hu (h k)) (hp.1 k)
  | chance n p next, h => by
      calc m = ∑ k, p k * m := by rw [← sum_mul, h.1.2, one_mul]
        _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_alone hu (h.2 k)) (h.1.1 k)

/-- if the robot helps one person, the mean of any `u` is at most `best`.

* `Ω`: the ends of the play (implicit)
* `α`: the strength (implicit)
* `y`: the values of the person (implicit)
* `u`: a number for each end (implicit)
* `T`: the play (implicit); its probabilities have to be laws

The result is the inequality. -/
theorem alone_le_best {α : ℝ} {y u : Ω → ℝ} :
    ∀ {T : Course Ω}, T.Ok → alone α y T u ≤ best u T
  | done ω, _ => le_rfl
  | robot n next, h => by
      have hp := soft_law α (fun j => alone α y (next j) y)
      calc alone α y (robot n next) u
          = ∑ k, soft α (fun j => alone α y (next j) y) k * alone α y (next k) u := by
            rw [alone]
        _ ≤ ∑ k, soft α (fun j => alone α y (next j) y) k * best u (robot n next) := by
            refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp.1 k)
            refine (alone_le_best (h k)).trans ?_
            rw [best]
            exact le_sup' (fun k => best u (next k)) (mem_univ k)
        _ = best u (robot n next) := by rw [← sum_mul, hp.2, one_mul]
  | chance n p next, h => by
      rw [alone, best]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (alone_le_best (h.2 k)) (h.1.1 k)

variable [Fintype I] [DecidableEq I]

/-- one lot before the play: what another report of person `i` changes is the weight of `i` times
what it would change if the robot helped nobody else.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: one can decide whether two persons are the same
* `α`: the strength of each person
* `w`: the weight of each person
* `x`: the reported values of each person
* `i`: a person
* `y`: another report of this person
* `T`: the play
* `u`: a number for each end

The result is the equation. -/
theorem lotOnce_change (α w : I → ℝ) (x : I → Ω → ℝ) (i : I) (y : Ω → ℝ) (T : Course Ω)
    (u : Ω → ℝ) : lotOnce α w (Function.update x i y) T u =
      lotOnce α w x T u + w i * (alone (α i) y T u - alone (α i) (x i) T u) := by
  simp only [lotOnce]
  rw [← add_sum_erase univ _ (mem_univ i),
    ← add_sum_erase univ (fun j => w j * alone (α j) (x j) T u) (mem_univ i),
    Function.update_self]
  have : ∑ j ∈ univ.erase i, w j * alone (α j) (Function.update x i y j) T u =
      ∑ j ∈ univ.erase i, w j * alone (α j) (x j) T u :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  ring

/-- **one lot before the play: a person's report has a small say.** Whatever person `i` reports, the
mean of a number between 0 and 1 changes by at most the weight of `i`, hence the probability of each
event at the end, too.

* `hw`, `hT`, `hu`: `∀ (i : I), 0 ≤ w i`; `T.Ok`; `∀ (ω : Ω), 0 ≤ u ω ∧ u ω ≤ 1`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: one can decide whether two persons are the same
* `α`: the strength of each person
* `w`: the weight of each person (implicit), with `hw`: not negative
* `x`: the reported values of each person
* `i`: a person
* `y`: another report of this person
* `T`: the play (implicit), with `hT`: its probabilities are laws
* `u`: a number for each end (implicit), with `hu`: between 0 and 1

The result is the inequality. -/
theorem once_say (α : I → ℝ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (x : I → Ω → ℝ) (i : I)
    (y : Ω → ℝ) {T : Course Ω} (hT : T.Ok) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) :
    |lotOnce α w (Function.update x i y) T u - lotOnce α w x T u| ≤ w i := by
  rw [lotOnce_change, add_sub_cancel_left, abs_mul, abs_of_nonneg (hw i)]
  have h1 := alone_between (α := α i) (y := y) hu hT
  have h2 := alone_between (α := α i) (y := x i) hu hT
  refine mul_le_of_le_one_right (hw i) (abs_le.2 ⟨?_, ?_⟩)
  · linarith [h1.1, h2.2]
  · linarith [h1.2, h2.1]

omit [DecidableEq I] in
/-- **one lot before the play: each person gets the share of the weight** of what the person would
get if the robot helped nobody else, counted from a lower bound of the values.

* `hw`, `hT`, `hx`: `IsLaw w`; `T.Ok`; `∀ (ω : Ω), m ≤ x i ω`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person (implicit), with `hw`: a law
* `x`: the reported values of each person
* `i`: a person
* `T`: the play (implicit), with `hT`: its probabilities are laws
* `m`: a lower bound (implicit), with `hx`: no end is worth less for `i`

The result is the inequality. -/
theorem once_share (α : I → ℝ) {w : I → ℝ} (hw : IsLaw w) (x : I → Ω → ℝ) (i : I)
    {T : Course Ω} (hT : T.Ok) {m : ℝ} (hx : ∀ ω, m ≤ x i ω) :
    w i * (alone (α i) (x i) T (x i) - m) ≤ lotOnce α w x T (x i) - m := by
  have h1 : lotOnce α w x T (x i) - m = ∑ j, w j * (alone (α j) (x j) T (x i) - m) := by
    simp only [lotOnce, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hw.2, one_mul]
  rw [h1]
  exact single_le_sum (f := fun j => w j * (alone (α j) (x j) T (x i) - m))
    (fun j _ => mul_nonneg (hw.1 j) (sub_nonneg.2 (le_alone hx hT))) (mem_univ i)

/-- **one lot before the play: what a wrong report can gain.** If `x i` are the true values of
person `i`, no other report `y` gives the person more than `w i` times the difference between the
best that the robot can do for the person and what it does when it helps nobody else.

* `hw`, `hT`: `∀ (i : I), 0 ≤ w i`; `T.Ok`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: one can decide whether two persons are the same
* `α`: the strength of each person
* `w`: the weight of each person (implicit), with `hw`: not negative
* `x`: the values of each person; those of `i` are the true ones
* `i`: a person
* `y`: another report of this person
* `T`: the play (implicit), with `hT`: its probabilities are laws

The result is the inequality. -/
theorem once_gain (α : I → ℝ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (x : I → Ω → ℝ) (i : I)
    (y : Ω → ℝ) {T : Course Ω} (hT : T.Ok) :
    lotOnce α w (Function.update x i y) T (x i) ≤
      lotOnce α w x T (x i) + w i * (best (x i) T - alone (α i) (x i) T (x i)) := by
  rw [lotOnce_change]
  have := mul_le_mul_of_nonneg_left (alone_le_best (α := α i) (y := y) (u := x i) hT) (hw i)
  linarith

omit [DecidableEq I] in
/-- **one lot before the play is the same as a lot in every choice with chances that change by
Bayes' rule**: after the action `k` the chance of person `i` is multiplied by the probability with
which the robot would have taken `k` for `i` alone, and divided by the sum of these products.

* `hw`: `IsLaw w`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person (implicit), with `hw`: a law
* `x`: the reported values of each person
* `n`: one less than the number of actions (implicit)
* `next`: the play after each action
* `u`: a number for each end

The result is the equation for a play that begins with a choice of the robot; `π i k` is the
probability of `k` if the robot helps `i` alone. -/
theorem once_robot (α : I → ℝ) {w : I → ℝ} (hw : IsLaw w) (x : I → Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Course Ω) (u : Ω → ℝ) :
    let π := fun (i : I) (k : Fin (n + 1)) =>
      soft (α i) (fun j => alone (α i) (x i) (next j) (x i)) k
    lotOnce α w x (robot n next) u =
      ∑ k, (∑ i, w i * π i k) *
        lotOnce α (fun i => w i * π i k / ∑ j, w j * π j k) x (next k) u := by
  intro π
  have hpos : ∀ k, 0 < ∑ j, w j * π j k := by
    intro k
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra h
      push Not at h
      have : ∑ i, w i ≤ 0 := sum_nonpos fun i _ => h i
      rw [hw.2] at this
      linarith
    exact lt_of_lt_of_le (mul_pos hi (soft_pos _ _ _))
      (single_le_sum (f := fun j => w j * π j k)
        (fun j _ => mul_nonneg (hw.1 j) (soft_pos _ _ _).le) (mem_univ i))
  simp only [lotOnce, alone, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  have := (hpos k).ne'
  field_simp
  simp only [π]
  ring

end Course

end SafeAgents.Constrained
