import Trial.Rules.WishesPlay

/-!
# A hint that hurts, and a robot that sees no use in asking

Two consequences of soft help if the type of the principal is uncertain.

**A hint can hurt.** In `Quest.hint_can_hurt` there are two types that agree on which of two actions
is the better one, but not on how much. The robot is soft, so it takes the worse action now and
then, and the more often the less seems to be at stake. If a hint tells it the type, the principal
is worse off on average than without the hint, for every strength `α`. The loss is at most `log 2 /
α` (`Quest.hint_loss_le`). It comes from the softness: if the robot counts its own freedom of choice
as well, and values a choice by the *soft maximum* `(1/α) log ∑ exp(α q)`, no hint lowers the value
(`Quest.softMax_hint`).

**A drawn type sees no use in asking.** `Quest.drawWay` is the way of a robot that in every choice
draws a type by its belief and does what it would do if this type was sure. For one choice this rule
is singled out by the demand that a hint before the choice changes nothing on average
(`Quest.drawStep_iff`, `Wishes.draw_iff_hint`). Each type is sure of itself. So to look for a sign
and then to go on is worth the same for it as to go on at once (`Quest.sureValue_sign`), and the
robot does both with the same probability, however much the sign would tell (`Quest.draw_no_ask`).
If asking has a price of `c` for every type, it is less probable than not asking by the factor
`exp(-α c)` (`Quest.draw_price`).

`WishesAskExample.lean` compares this with the mean in an example.

Definitions: `Quest.two`, `Quest.agree`, `Quest.known`, `Quest.sureValue`, `Quest.drawStep`,
`Quest.drawWay`.
-/

namespace SafeAgents.Constrained.Quest

open Finset

open Course (soft soft_law soft_pos soft_loss soft_one alone)

variable {Θ Ω : Type}

/-! ### A hint can hurt -/

/-- one choice between two ends.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `ω`: the end after the first action
* `ω'`: the end after the second action

The result is a play. -/
def two (ω ω' : Ω) : Quest Θ Ω := robot 1 fun k => if k = 0 then done ω else done ω'

/-- two types that agree on what is better: the end `true` is worth `2 log 2 / α` more than `false`
for the first type, and `6 log 2 / α` more for the second one.

* `α`: the strength of the help, which sets the scale
* `θ`: the type
* `ω`: the end

The result is a number, how good the end is for the type. -/
noncomputable def agree (α : ℝ) (θ : Fin 2) (ω : Bool) : ℝ :=
  if ω then Real.log 2 / α * (if θ = 0 then 2 else 6) else 0

/-- the soft choice between two actions.

* `α`: the strength
* `q`: the value of each action
* `k`: the action

The result is the formula for its probability. -/
theorem soft_pair (α : ℝ) (q : Fin (1 + 1) → ℝ) (k : Fin (1 + 1)) :
    soft α q k = Real.exp (α * q k) / (Real.exp (α * q 0) + Real.exp (α * q 1)) :=
  congrArg (Real.exp (α * q k) / ·) (Fin.sum_univ_two _)

/-- what the principal gets in one choice between two ends, if the second end is worth 0 for each
type.

* `h`, `hb`: `∀ (θ : Θ), x θ false = 0`; `∑ θ, b θ = 1`
* `Θ`: the types of the principal (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is, with `h`: the second end is worth 0
* `b`: the belief (implicit), with `hb`: its weights add up to 1

The result is the formula for the mean of how good the end is. -/
theorem meanWay_two [Fintype Θ] (α : ℝ) (x : Θ → Bool → ℝ) (h : ∀ θ, x θ false = 0) {b : Θ → ℝ}
    (hb : ∑ θ, b θ = 1) :
    meanWay α x (two true false) b x = Real.exp (α * ∑ θ, b θ * x θ true) /
      (Real.exp (α * ∑ θ, b θ * x θ true) + 1) * ∑ θ, b θ * x θ true := by
  have e0 : ∑ θ, b θ * x θ false = 0 := sum_eq_zero fun θ _ => by rw [h θ, mul_zero]
  have v0 : meanWay α x (done true) b x = ∑ θ, b θ * x θ true := rfl
  have v1 : meanWay α x (done false) b x = 0 := e0
  rw [two, meanWay, Fin.sum_univ_two, hb, div_one, soft_pair, soft_pair]
  show Real.exp (α * meanWay α x (done true) b x) / (Real.exp (α * meanWay α x (done true) b x) +
      Real.exp (α * meanWay α x (done false) b x)) * meanWay α x (done true) b x +
    Real.exp (α * meanWay α x (done false) b x) / (Real.exp (α * meanWay α x (done true) b x) +
      Real.exp (α * meanWay α x (done false) b x)) * meanWay α x (done false) b x = _
  rw [v0, v1, mul_zero, mul_zero, add_zero, Real.exp_zero]

/-- **a hint can hurt**, whatever the strength of the help is: two types agree on the better one of
two ends, and a hint that tells the type lowers the mean of how good the end is.

* `hα`: `0 < α`
* `α`: the strength of the help (implicit), with `hα`: positive

The result: each type finds `true` better than `false`, and with even chances of the two types the
mean after the hint is smaller than the value without it. -/
theorem hint_can_hurt {α : ℝ} (hα : 0 < α) :
    (∀ θ, agree α θ false < agree α θ true) ∧
      ∑ σ : Fin 2, 1 / 2 * meanWay α (agree α) (two true false) (Pi.single σ 1) (agree α) <
        meanWay α (agree α) (two true false) (fun _ => 1 / 2) (agree α) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro θ
    simp only [agree, ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> positivity
  · have h0 : ∀ θ, agree α θ false = 0 := fun θ => by simp [agree]
    have pw : ∀ k : ℕ, Real.exp (Real.log 2 * k) = 2 ^ k := fun k => by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have s0 : ∑ θ : Fin 2, (Pi.single 0 1 : Fin 2 → ℝ) θ * agree α θ true =
        Real.log 2 / α * 2 := by simp [Fin.sum_univ_two, agree]
    have s1 : ∑ θ : Fin 2, (Pi.single 1 1 : Fin 2 → ℝ) θ * agree α θ true =
        Real.log 2 / α * 6 := by simp [Fin.sum_univ_two, agree]
    have s2 : ∑ θ : Fin 2, (fun _ => 1 / 2 : Fin 2 → ℝ) θ * agree α θ true =
        Real.log 2 / α * 4 := by
      simp [Fin.sum_univ_two, agree]
      ring
    have ex : ∀ k : ℕ, Real.exp (α * (Real.log 2 / α * k)) = 2 ^ k := fun k => by
      rw [← pw k]
      congr 1
      field_simp
    have e2 := ex 2
    have e4 := ex 4
    have e6 := ex 6
    push_cast at e2 e4 e6
    rw [Fin.sum_univ_two, meanWay_two α _ h0 (by simp), meanWay_two α _ h0 (by simp),
      meanWay_two α _ h0 (by norm_num [Fin.sum_univ_two]), s0, s1, s2, e2, e4, e6]
    have hp : 0 < Real.log 2 / α := div_pos hl hα
    nlinarith

/-- **with the soft maximum no hint lowers the value.**

* `hα`, `hw`: `0 < α`; `IsLaw w`
* `S`: what the hint may say (implicit)
* `[Fintype S]`: finitely many hints
* `n`: one less than the number of actions (implicit)
* `α`: the strength of the help (implicit), with `hα`: positive
* `w`: the chance of each hint (implicit), with `hw`: a probability law
* `q`: the value of each action after each hint

The result: the soft maximum of the mean values is at most the mean of the soft maxima. -/
theorem softMax_hint {S : Type} [Fintype S] {n : ℕ} {α : ℝ} (hα : 0 < α) {w : S → ℝ}
    (hw : IsLaw w) (q : S → Fin (n + 1) → ℝ) :
    1 / α * Real.log (∑ k, Real.exp (α * ∑ σ, w σ * q σ k)) ≤
      ∑ σ, w σ * (1 / α * Real.log (∑ k, Real.exp (α * q σ k))) := by
  have hZ : ∀ σ, 0 < ∑ k, Real.exp (α * q σ k) := fun σ =>
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  set G : S → ℝ := fun σ => Real.log (∑ k, Real.exp (α * q σ k)) with hG
  have h1 : ∀ k, Real.exp (α * ∑ σ, w σ * q σ k) ≤
      Real.exp (∑ σ, w σ * G σ) * ∑ σ, w σ * (Real.exp (α * q σ k) / Real.exp (G σ)) := fun k => by
    have h := convexOn_exp.map_sum_le (t := univ) (w := w) (p := fun σ => α * q σ k - G σ)
      (fun σ _ => hw.1 σ) hw.2 fun σ _ => Set.mem_univ _
    simp only [smul_eq_mul, Real.exp_sub] at h
    have e : α * ∑ σ, w σ * q σ k = ∑ σ, w σ * G σ + ∑ σ, w σ * (α * q σ k - G σ) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun σ _ => by ring
    rw [e, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have h2 : ∑ k, Real.exp (α * ∑ σ, w σ * q σ k) ≤ Real.exp (∑ σ, w σ * G σ) := by
    refine (sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
    rw [← mul_sum, sum_comm]
    have e : ∀ σ, ∑ k, w σ * (Real.exp (α * q σ k) / Real.exp (G σ)) = w σ := fun σ => by
      rw [← mul_sum, ← sum_div, hG, Real.exp_log (hZ σ), div_self (hZ σ).ne', mul_one]
    rw [sum_congr rfl fun σ _ => e σ, hw.2, mul_one]
  have h3 := (Real.log_le_iff_le_exp
    (sum_pos (fun k _ => Real.exp_pos (α * ∑ σ, w σ * q σ k)) univ_nonempty)).2 h2
  have h4 := mul_le_mul_of_nonneg_left h3 (one_div_pos.2 hα).le
  refine h4.trans (le_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun σ _ => by ring

/-! ### A robot that draws a guess -/

/-- the play if the type is known: each event has the probability that it has for this type.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `θ`: the type

The result: for a play with signs, a play without them. -/
def known (θ : Θ) : Quest Θ Ω → Course Ω
  | done ω => .done ω
  | robot n next => .robot n fun k => known θ (next k)
  | sign n p next => .chance n (p θ) fun k => known θ (next k)

/-- how good a play is for a type if the robot takes this type for sure and helps it.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `η`: the type
* `T`: the play

The result is a number, the mean of how good the end is for `η`. -/
noncomputable def sureValue (α : ℝ) (x : Θ → Ω → ℝ) (η : Θ) (T : Quest Θ Ω) : ℝ :=
  alone α (x η) (known η T) (x η)

/-- **one choice of a robot that draws a type by its belief** and does what it would do if this type
was sure.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `n`: one less than the number of actions (implicit)
* `next`: the rest of the play after each action
* `b`: the belief
* `k`: the action

The result is a number, the probability of the action `k`. -/
noncomputable def drawStep [Fintype Θ] (α : ℝ) (x : Θ → Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Quest Θ Ω) (b : Θ → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ η, b η * soft α (fun j => sureValue α x η (next j)) k

/-- **the robot draws a type in every choice**, by the belief that it has then.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is

The result: for a play, the weights `b` of the types and a number `u` for each type and end, the sum
over the types of `b` times the mean of `u` at the end. -/
noncomputable def drawWay [Fintype Θ] (α : ℝ) (x : Θ → Ω → ℝ) :
    Quest Θ Ω → (Θ → ℝ) → (Θ → Ω → ℝ) → ℝ
  | done ω, b, u => ∑ θ, b θ * u θ ω
  | robot _ next, b, u =>
      ∑ k, drawStep α x next b k / (∑ θ, b θ) * drawWay α x (next k) b u
  | sign _ p next, b, u => ∑ k, drawWay α x (next k) (fun θ => b θ * p θ k) u

/-- **the drawn type, by two axioms, in a choice within a play**: if a type is sure, the robot does
what helps this type, and a hint just before the choice changes nothing on average.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `n`: one less than the number of actions (implicit)
* `next`: the rest of the play after each action
* `k`: an action
* `F`: the probability of `k` for each belief

The result is the equivalence: both axioms hold for `F` if and only if it is the probability of `k`
for a type that is drawn by the belief. -/
theorem drawStep_iff [Fintype Θ] [DecidableEq Θ] (α : ℝ) (x : Θ → Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Quest Θ Ω) (k : Fin (n + 1)) (F : (Θ → ℝ) → ℝ) :
    ((∀ η, F (Pi.single η 1) = soft α (fun j => sureValue α x η (next j)) k) ∧ HintNeutral F) ↔
      ∀ b, IsLaw b → F b = drawStep α x next b k := mean_iff_neutral F _

/-- the probabilities of a choice with a drawn type are a law.

* `hb`: `IsLaw b`
* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `n`: one less than the number of actions (implicit)
* `next`: the rest of the play after each action
* `b`: the belief (implicit), with `hb`: a probability law

The result is that they are a law. -/
theorem drawStep_law [Fintype Θ] (α : ℝ) (x : Θ → Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Quest Θ Ω) {b : Θ → ℝ} (hb : IsLaw b) : IsLaw (drawStep α x next b) := by
  refine ⟨fun k => sum_nonneg fun η _ => mul_nonneg (hb.1 η) ((soft_law _ _).1 k), ?_⟩
  unfold drawStep
  rw [sum_comm, sum_congr rfl fun η _ => by rw [← mul_sum, (soft_law _ _).2, mul_one], hb.2]

/-- **who is sure of the type finds no use in a sign**: to see it first and then to go on is worth
the same.

* `hp`: `IsLaw (p η)`
* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `η`: the type (implicit)
* `m`: one less than the number of signs (implicit)
* `p`: for each type, the probability of each sign (implicit), with `hp`: a law for `η`
* `T`: the play that follows

The result is the equation of the two values. -/
theorem sureValue_sign (α : ℝ) (x : Θ → Ω → ℝ) {η : Θ} {m : ℕ} {p : Θ → Fin (m + 1) → ℝ}
    (hp : IsLaw (p η)) (T : Quest Θ Ω) :
    sureValue α x η (sign m p fun _ => T) = sureValue α x η T := by
  show ∑ k, p η k * sureValue α x η T = _
  rw [← sum_mul, hp.2, one_mul]

/-- **what a price does to a drawn type**: an action that is worse than another one by `c` for each
type is less probable by the factor `exp(-α c)`.

* `h`: `∀ (η : Θ), sureValue α x η (next j) = sureValue α x η (next i) - c`
* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `n`: one less than the number of actions (implicit)
* `next`: the rest of the play after each action
* `i`: an action (implicit)
* `j`: another action (implicit)
* `c`: the price (implicit), with `h`: by so much `j` is worse than `i`, if any type is taken for
  sure
* `b`: the belief

The result is the equation. -/
theorem draw_price [Fintype Θ] (α : ℝ) (x : Θ → Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Quest Θ Ω) {i j : Fin (n + 1)} {c : ℝ}
    (h : ∀ η, sureValue α x η (next j) = sureValue α x η (next i) - c) (b : Θ → ℝ) :
    drawStep α x next b j = Real.exp (-(α * c)) * drawStep α x next b i := by
  unfold drawStep
  rw [mul_sum]
  refine sum_congr rfl fun η _ => ?_
  have e : α * (sureValue α x η (next i) - c) = -(α * c) + α * sureValue α x η (next i) := by ring
  simp only [soft]
  rw [h η, e, Real.exp_add]
  ring

/-- **a drawn type sees no use in asking**: to look for a sign first and then to go on as after the
action `i` has the same probability as `i`.

* `hp`, `h`: `∀ (θ : Θ), IsLaw (p θ)`; `next j = sign m p fun x => next i`
* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `n`: one less than the number of actions (implicit)
* `next`: the rest of the play after each action
* `i`: an action (implicit)
* `j`: the action of asking first (implicit), with `h`: a sign comes, and the play goes on as after
  `i`
* `m`: one less than the number of signs (implicit)
* `p`: for each type, the probability of each sign (implicit), with `hp`: laws
* `b`: the belief

The result is the equation of the two probabilities. -/
theorem draw_no_ask [Fintype Θ] (α : ℝ) (x : Θ → Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Quest Θ Ω) {i j : Fin (n + 1)} {m : ℕ} {p : Θ → Fin (m + 1) → ℝ}
    (hp : ∀ θ, IsLaw (p θ)) (h : next j = sign m p fun _ => next i) (b : Θ → ℝ) :
    drawStep α x next b j = drawStep α x next b i := by
  rw [draw_price α x next (i := i) (j := j) (c := 0) (fun η => by
    rw [h, sureValue_sign α x (hp η), sub_zero]) b, mul_zero, neg_zero, Real.exp_zero, one_mul]

end SafeAgents.Constrained.Quest
