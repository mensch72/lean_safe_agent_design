import Trial.Rules.PrincipalsTurns
import Trial.Rules.Ledger

/-!
# A record in plays whose choices change what comes later

`Ledger.lean` looks at a row of choices, and what is due to a person counts the lots of the choices
that really come about. Here a play is a finite tree (`Course`), so a choice can change which
choices come later and what they offer. The robot has some lots as a reference, for example a new
lot in every choice about whom it helps. What can it promise if it keeps a record and draws no lot?

* `Course.Ahead`: lots that only look ahead; `Course.worth s u T`: the mean of `u` at the end if the
  robot draws its actions by such lots `s`.
* `Course.Sure T f`: `f` gives the means of some way to choose without a lot. It may depend on all
  that has happened.
* `Course.Steps G V T`: no choice changes the number `V` by more than `G`. `Course.stakes V T`: what
  the choices can take from `V`, added up over the play.
* `Course.byRecord`: **the record.** The robot takes in each choice an action after which `∑_i
  exp(lam · lack_i)` is least. What person `i` lacks is a sum over the choices so far: the mean of a
  number `V i` under the lots, less `V i` after the action that was taken.
* `Course.Promise p x V U`: what is asked of numbers `U i` that the robot promises to the persons,
  if the lots are `p` and the record reads `V i`.

`Promise.le_worth`: **with the lots each person gets at least `U i` on average.** `Promise.kept`:
**with a record and no lot each person gets at least `U i − G √(2 K ln N)`, on average over
chance,** if there are `N ≥ 2` persons, at most `K` choices on each way through the play, and no
choice changes a number `V i` by more than `G`. The proof is the one of `Ledger.ledger_share`: the
sum above grows by at most the factor `exp(lam² G²/2)` in each choice, whatever comes later.

`LedgerAheadShare.lean` gets shares from this, and `LedgerAheadLimits.lean` shows that its
conditions are needed.
-/

namespace SafeAgents.Constrained

open Finset

namespace Course

variable {Ω I : Type}

/-- **Lots that only look ahead**: for each choice a number for each action, meant as its
probability, which may depend on what can follow after each action, and not on what has happened
before.

* `Ω`: the ends of the play

The result is a type. -/
abbrev Ahead (Ω : Type) : Type := ∀ n : ℕ, (Fin (n + 1) → Course Ω) → Fin (n + 1) → ℝ

/-- The mean of a number at the end if the robot draws its actions by the lots `s`.

* `Ω`: the ends of the play (implicit)
* `s`: the lots
* `u`: a number for each end

The result is a number for each play. -/
noncomputable def worth (s : Ahead Ω) (u : Ω → ℝ) : Course Ω → ℝ
  | done ω => u ω
  | robot n next => ∑ k, s n next k * worth s u (next k)
  | chance _ q next => ∑ k, q k * worth s u (next k)

/-- **Ways to choose without a lot**: `Sure T f` says that there is a way to choose one action at
each choice of the play `T`, perhaps depending on all that has happened, for which `f u` is the mean
of `u` at the end, for every `u`.

* `Ω`: the ends of the play (implicit)

The result: for a play and a function that gives a mean for each number at the end, a proposition.
-/
inductive Sure : Course Ω → ((Ω → ℝ) → ℝ) → Prop
  /-- the play has ended

  * `ω`: the end -/
  | done (ω : Ω) : Sure (Course.done ω) fun u => u ω
  /-- the way takes one action

  * `n`: one less than the number of actions (implicit)
  * `next`: the rest of the play after each action (implicit)
  * `k`: the action
  * `f`: the means after this action (implicit)
  * `h`: they are those of a way to choose without a lot -/
  | robot {n : ℕ} {next : Fin (n + 1) → Course Ω} (k : Fin (n + 1)) {f : (Ω → ℝ) → ℝ}
      (h : Sure (next k) f) : Sure (Course.robot n next) f
  /-- something happens, and the way can go on differently after each event

  * `n`: one less than the number of events (implicit)
  * `q`: the probability of each event (implicit)
  * `next`: the rest of the play after each event (implicit)
  * `f`: the means after each event (implicit)
  * `h`: they are those of a way to choose without a lot -/
  | chance {n : ℕ} {q : Fin (n + 1) → ℝ} {next : Fin (n + 1) → Course Ω}
      {f : Fin (n + 1) → (Ω → ℝ) → ℝ} (h : ∀ k, Sure (next k) (f k)) :
      Sure (Course.chance n q next) fun u => ∑ k, q k * f k u

/-- **No choice changes the number `V` by more than `G`**: at each choice of the play, the numbers
after any two actions differ by at most `G`.

* `Ω`: the ends of the play (implicit)
* `G`: the bound
* `V`: a number for each point of the play

The result is a proposition for each play. -/
def Steps (G : ℝ) (V : Course Ω → ℝ) : Course Ω → Prop
  | done _ => True
  | robot _ next => (∀ k l, V (next k) - V (next l) ≤ G) ∧ ∀ k, Steps G V (next k)
  | chance _ _ next => ∀ k, Steps G V (next k)

/-- **What the choices can take from `V`, added up**: at each choice `V` before it, less the least
`V` after an action; then the sum over the choices of the play, on average over chance, for the
actions with the greatest sum.

* `Ω`: the ends of the play (implicit)
* `V`: a number for each point of the play, for example what a person can still get

The result is a number for each play. -/
noncomputable def stakes (V : Course Ω → ℝ) : Course Ω → ℝ
  | done _ => 0
  | robot n next => (V (robot n next) - univ.inf' univ_nonempty fun k => V (next k)) +
      univ.sup' univ_nonempty fun k => stakes V (next k)
  | chance _ q next => ∑ k, q k * stakes V (next k)

/-- **What is asked of a promise** `U`, if the lots are `p` and the record reads the numbers `V`: at
an end it is at most what the person gets; and in no choice it falls short by more than what the
record writes down.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `p`: the lots
* `x`: for each person, how good each end is
* `V`: for each person, the number that the record reads, at each point of the play
* `U`: for each person, what is promised, at each point of the play

The result is a proposition. -/
structure Promise (p : Ahead Ω) (x : I → Ω → ℝ) (V U : I → Course Ω → ℝ) : Prop where
  /-- at an end no more is promised than what the person gets

  * `i`: a person
  * `ω`: the end -/
  done : ∀ i ω, U i (Course.done ω) ≤ x i ω
  /-- after each action the promise has fallen by at most what the record writes down for this
  person

  * `i`: a person
  * `n`: one less than the number of actions
  * `next`: the rest of the play after each action
  * `k`: the action -/
  robot : ∀ i n next k, U i (Course.robot n next) ≤
    U i (next k) + (∑ j, p n next j * V i (next j) - V i (next k))
  /-- before an event no more is promised than the mean of what is promised after it

  * `i`: a person
  * `n`: one less than the number of events
  * `q`: the probability of each event
  * `next`: the rest of the play after each event -/
  chance : ∀ i n q next, U i (Course.chance n q next) ≤ ∑ k, q k * U i (next k)

/-- **With the lots each person gets at least what is promised**, on average.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `p`, `hp`: the lots, which are laws
* `x`: for each person, how good each end is (implicit)
* `V`: for each person, the number that the record reads, at each point of the play (implicit)
* `U`: for each person, what is promised, at each point of the play (implicit)
* `h`: the promise is as is asked
* `i`: a person
* `T`: the play (implicit)

The result: for a play whose events have proper probabilities, an inequality. -/
theorem Promise.le_worth {p : Ahead Ω} {x : I → Ω → ℝ} {V U : I → Course Ω → ℝ}
    (h : Promise p x V U) (hp : ∀ n next, IsLaw (p n next)) (i : I) :
    ∀ {T : Course Ω}, T.Ok → U i T ≤ worth p (x i) T
  | .done ω, _ => h.done i ω
  | .robot n next, hT => by
    have h1 : ∀ k, U i (Course.robot n next) - ∑ j, p n next j * V i (next j) + V i (next k) ≤
        worth p (x i) (next k) := fun k => by
      have a := h.robot i n next k
      have b := h.le_worth hp i (hT k)
      linarith
    have h2 : ∑ k, p n next k *
        (U i (Course.robot n next) - ∑ j, p n next j * V i (next j) + V i (next k)) =
          U i (Course.robot n next) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, (hp n next).2]
      ring
    rw [← h2]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) ((hp n next).1 k)
  | .chance _ q next, hT => (h.chance ..).trans
      (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h.le_worth hp i (hT.2 k)) (hT.1.1 k))

/-- The mean of `exp(lam (μ − X))` is at most `exp(lam² G²/2)`, where `μ` is the mean of `X`.

* `n`: one less than the number of actions (implicit)
* `p`, `hp`: a law on the actions
* `X`, `G`, `hG`, `hX`: a number for each action; two of them differ by at most `G > 0`
* `lam`, `hl`: a factor, not negative

The result is an inequality. -/
theorem exp_step {n : ℕ} {p X : Fin (n + 1) → ℝ} (hp : IsLaw p) {G lam : ℝ} (hG : 0 < G)
    (hl : 0 ≤ lam) (hX : ∀ k l, X k - X l ≤ G) :
    ∑ k, p k * Real.exp (lam * (∑ j, p j * X j - X k)) ≤ Real.exp (lam ^ 2 * G ^ 2 / 2) := by
  obtain ⟨m, hm⟩ := Finite.exists_min X
  have hY : ∀ k, 0 ≤ X k - X m := fun k => sub_nonneg.2 (hm k)
  have key := Ledger.exp_mean_le (θ := 1 - lam * G / 2) hp hG
    (by have := mul_nonneg hl hG.le; linarith) hY (fun k => hX k m)
  have e : ∑ j, p j * (X j - X m) = ∑ j, p j * X j - X m := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul]
  have hμ : ∑ j, p j * (X j - X m) ≤ G := by
    calc ∑ j, p j * (X j - X m) ≤ ∑ j, p j * G :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hX k m) (hp.1 k)
      _ = G := by rw [← sum_mul, hp.2, one_mul]
  set μ := ∑ j, p j * (X j - X m) with hμd
  clear_value μ
  have h1 : ∀ k, Real.exp (lam * (∑ j, p j * X j - X k)) ≤ Real.exp (lam ^ 2 * G ^ 2 / 2) *
      Real.exp (2 * (1 - (1 - lam * G / 2)) / G * ((1 - lam * G / 2) * μ - (X k - X m))) := by
    intro k
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hc : 2 * (1 - (1 - lam * G / 2)) / G = lam := by
      field_simp
      ring
    rw [hc]
    have h3 : ∑ j, p j * X j = μ + X m := by linarith
    have h4 : lam ^ 2 * G * μ ≤ lam ^ 2 * G * G :=
      mul_le_mul_of_nonneg_left hμ (by positivity)
    rw [h3]
    nlinarith
  calc ∑ k, p k * Real.exp (lam * (∑ j, p j * X j - X k))
      ≤ ∑ k, p k * (Real.exp (lam ^ 2 * G ^ 2 / 2) *
        Real.exp (2 * (1 - (1 - lam * G / 2)) / G * ((1 - lam * G / 2) * μ - (X k - X m)))) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (hp.1 k)
    _ = Real.exp (lam ^ 2 * G ^ 2 / 2) * ∑ k, p k *
        Real.exp (2 * (1 - (1 - lam * G / 2)) / G * ((1 - lam * G / 2) * μ - (X k - X m))) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ Real.exp (lam ^ 2 * G ^ 2 / 2) * 1 :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := mul_one _

variable [Fintype I]

/-- What a person lacks after an action: what they lacked before, plus the mean of `V i` under the
lots, less `V i` after the action.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `n`: one less than the number of actions (implicit)
* `p`: the lots
* `V`: for each person, the number that the record reads, at each point of the play
* `next`: the rest of the play after each action
* `R`: what each person lacks so far
* `k`: the action
* `i`: a person

The result is a number. -/
noncomputable def lacks (p : Ahead Ω) (V : I → Course Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Course Ω) (R : I → ℝ) (k : Fin (n + 1)) (i : I) : ℝ :=
  R i + (∑ j, p n next j * V i (next j) - V i (next k))

/-- Some action makes the sum of the numbers `exp(lam · lack)` least.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `n`: one less than the number of actions (implicit)
* `[Fintype I]`: finitely many persons
* `lam`: how strongly a lack counts
* `p`: the lots
* `V`: for each person, the number that the record reads, at each point of the play
* `next`: the rest of the play after each action
* `R`: what each person lacks so far

The result: there is an action for which this sum is at most that for every other action. -/
theorem exists_leastLack (lam : ℝ) (p : Ahead Ω) (V : I → Course Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Course Ω) (R : I → ℝ) :
    ∃ k, ∀ l, ∑ i, Real.exp (lam * lacks p V next R k i) ≤
      ∑ i, Real.exp (lam * lacks p V next R l i) :=
  Finite.exists_min fun k => ∑ i, Real.exp (lam * lacks p V next R k i)

/-- An action after which the sum of the numbers `exp(lam · lack)` is least.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `n`: one less than the number of actions (implicit)
* `[Fintype I]`: finitely many persons
* `lam`: how strongly a lack counts
* `p`: the lots
* `V`: for each person, the number that the record reads, at each point of the play
* `next`: the rest of the play after each action
* `R`: what each person lacks so far

The result is an action. -/
noncomputable def leastLack (lam : ℝ) (p : Ahead Ω) (V : I → Course Ω → ℝ) {n : ℕ}
    (next : Fin (n + 1) → Course Ω) (R : I → ℝ) : Fin (n + 1) :=
  (exists_leastLack lam p V next R).choose

/-- **Help by a record, without a lot**: the robot always takes the action `leastLack` and writes
down what each person lacks after it.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `lam`: how strongly a lack counts
* `p`: the lots
* `V`: for each person, the number that the record reads, at each point of the play

The result: for a play, what each person lacks at its start, and a number for each end, the mean of
this number. -/
noncomputable def byRecord (lam : ℝ) (p : Ahead Ω) (V : I → Course Ω → ℝ) :
    Course Ω → (I → ℝ) → (Ω → ℝ) → ℝ
  | done ω, _, u => u ω
  | robot _ next, R, u => byRecord lam p V (next (leastLack lam p V next R))
      (lacks p V next R (leastLack lam p V next R)) u
  | chance _ q next, R, u => ∑ k, q k * byRecord lam p V (next k) R u

/-- This is a way to choose without a lot.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `lam`: how strongly a lack counts
* `p`: the lots
* `V`: for each person, the number that the record reads, at each point of the play
* `T`: the play
* `R`: what each person lacks so far

The result is `Sure`. -/
theorem sure_byRecord (lam : ℝ) (p : Ahead Ω) (V : I → Course Ω → ℝ) :
    ∀ (T : Course Ω) (R : I → ℝ), Sure T (byRecord lam p V T R)
  | done ω, _ => Sure.done ω
  | robot _ next, R => Sure.robot (leastLack lam p V next R) (sure_byRecord lam p V _ _)
  | chance _ _ next, R => Sure.chance fun k => sure_byRecord lam p V (next k) R

/-- After the action `leastLack` the sum of the numbers `exp(lam · lack)` is at most `exp(lam²
G²/2)` times what it was.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `n`: one less than the number of actions (implicit)
* `[Fintype I]`: finitely many persons
* `lam`, `hl`: how strongly a lack counts, a positive number
* `G`, `hG`, `hS`: the bound, which is positive; this choice changes no number `V i` by more
* `p`, `hp`: the lots, which are a law at this choice
* `V`: for each person, the number that the record reads, at each point of the play (implicit)
* `next`: the rest of the play after each action (implicit)
* `R`: what each person lacks so far

The result is an inequality. -/
theorem lack_step {lam G : ℝ} (hl : 0 < lam) (hG : 0 < G) {p : Ahead Ω}
    {V : I → Course Ω → ℝ} {n : ℕ} {next : Fin (n + 1) → Course Ω} (hp : IsLaw (p n next))
    (hS : ∀ i k l, V i (next k) - V i (next l) ≤ G) (R : I → ℝ) :
    ∑ i, Real.exp (lam * lacks p V next R (leastLack lam p V next R) i) ≤
      (∑ i, Real.exp (lam * R i)) * Real.exp (lam ^ 2 * G ^ 2 / 2) := by
  have h0 := (exists_leastLack lam p V next R).choose_spec
  calc ∑ i, Real.exp (lam * lacks p V next R (leastLack lam p V next R) i)
      = ∑ k, p n next k *
        ∑ i, Real.exp (lam * lacks p V next R (leastLack lam p V next R) i) := by
        rw [← sum_mul, hp.2, one_mul]
    _ ≤ ∑ k, p n next k * ∑ i, Real.exp (lam * lacks p V next R k i) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h0 k) (hp.1 k)
    _ = ∑ i, Real.exp (lam * R i) * ∑ k, p n next k *
        Real.exp (lam * (∑ j, p n next j * V i (next j) - V i (next k))) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
        rw [lacks, mul_add, Real.exp_add]
        ring
    _ ≤ ∑ i, Real.exp (lam * R i) * Real.exp (lam ^ 2 * G ^ 2 / 2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (exp_step hp hG hl.le fun k l => hS i k l) (Real.exp_pos _).le
    _ = _ := by rw [sum_mul]

/-- **What the record loses against the promise**, for any strength `lam` and whatever each person
lacks at the start.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `lam`, `hl`: how strongly a lack counts, a positive number
* `G`, `hG`: the bound, which is positive
* `p`, `hp`: the lots, which are laws
* `x`: for each person, how good each end is (implicit)
* `V`: for each person, the number that the record reads, at each point of the play (implicit)
* `U`: for each person, what is promised, at each point of the play (implicit)
* `h`: the promise is as is asked
* `T`: the play (implicit)

The result: for a play whose events have proper probabilities and in which no choice changes a
number `V i` by more than `G`, an inequality for each person. -/
theorem Promise.record {lam G : ℝ} (hl : 0 < lam) (hG : 0 < G) {p : Ahead Ω}
    {x : I → Ω → ℝ} {V U : I → Course Ω → ℝ} (h : Promise p x V U)
    (hp : ∀ n next, IsLaw (p n next)) :
    ∀ {T : Course Ω}, T.Ok → (∀ i, T.Steps G (V i)) → ∀ (R : I → ℝ) (i : I),
      U i T + R i - byRecord lam p V T R (x i) ≤
        Real.log (∑ j, Real.exp (lam * R j)) / lam + T.choices * (lam * G ^ 2 / 2)
  | .done ω, _, _, R, i => by
    have h1 := h.done i ω
    have h2 : Real.exp (lam * R i) ≤ ∑ j, Real.exp (lam * R j) :=
      single_le_sum (f := fun j => Real.exp (lam * R j)) (fun j _ => (Real.exp_pos _).le)
        (mem_univ i)
    have h3 : R i ≤ Real.log (∑ j, Real.exp (lam * R j)) / lam := by
      rw [le_div_iff₀ hl, mul_comm]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h2)).2 h2
    have h4 : ((Course.done ω : Course Ω).choices : ℝ) * (lam * G ^ 2 / 2) = 0 := by simp [choices]
    rw [h4]
    show U i (Course.done ω) + R i - x i ω ≤ _
    linarith
  | .robot n next, hT, hS, R, i => by
    set k := leastLack lam p V next R with hk
    have ih := h.record hl hG hp (hT k) (fun j => (hS j).2 k) (lacks p V next R k) i
    have h1 := h.robot i n next k
    have hs := lack_step hl hG (hp n next) (fun j => (hS j).1) R
    rw [← hk] at hs
    have hpos : 0 < ∑ j, Real.exp (lam * lacks p V next R k j) :=
      sum_pos (fun j _ => Real.exp_pos _) ⟨i, mem_univ i⟩
    have hpos' : 0 < ∑ j, Real.exp (lam * R j) :=
      sum_pos (fun j _ => Real.exp_pos _) ⟨i, mem_univ i⟩
    have h2 : Real.log (∑ j, Real.exp (lam * lacks p V next R k j)) / lam ≤
        Real.log (∑ j, Real.exp (lam * R j)) / lam + lam * G ^ 2 / 2 := by
      have a := Real.log_le_log hpos hs
      rw [Real.log_mul hpos'.ne' (Real.exp_pos _).ne', Real.log_exp] at a
      rw [div_le_iff₀ hl]
      have b : (Real.log (∑ j, Real.exp (lam * R j)) / lam + lam * G ^ 2 / 2) * lam =
          Real.log (∑ j, Real.exp (lam * R j)) + lam ^ 2 * G ^ 2 / 2 := by
        field_simp
      rw [b]
      exact a
    have h3 : ((next k).choices : ℝ) + 1 ≤ ((Course.robot n next : Course Ω).choices : ℝ) := by
      have a : (next k).choices ≤ univ.sup fun k => (next k).choices :=
        le_sup (f := fun k => (next k).choices) (mem_univ k)
      have b : (Course.robot n next : Course Ω).choices =
          (univ.sup fun k => (next k).choices) + 1 := rfl
      rw [b]
      push_cast
      exact_mod_cast Nat.succ_le_succ a
    have h4 : 0 ≤ lam * G ^ 2 / 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    have h6 : byRecord lam p V (Course.robot n next) R (x i) =
        byRecord lam p V (next k) (lacks p V next R k) (x i) := rfl
    have h7 : lacks p V next R k i = R i + (∑ j, p n next j * V i (next j) - V i (next k)) := rfl
    rw [h6]
    rw [h7] at ih
    nlinarith
  | .chance n q next, hT, hS, R, i => by
    have h1 := h.chance i n q next
    have ih := fun k => h.record hl hG hp (hT.2 k) (fun j => hS j k) R i
    have h2 : ∀ k, ((next k).choices : ℝ) ≤
        ((Course.chance n q next : Course Ω).choices : ℝ) := fun k => by
      have a : (next k).choices ≤ univ.sup fun k => (next k).choices :=
        le_sup (f := fun k => (next k).choices) (mem_univ k)
      exact_mod_cast a
    have h4 : 0 ≤ lam * G ^ 2 / 2 := by positivity
    set B := Real.log (∑ j, Real.exp (lam * R j)) / lam +
      ((Course.chance n q next : Course Ω).choices : ℝ) * (lam * G ^ 2 / 2) with hB
    have h3 : ∀ k, U i (next k) + R i - byRecord lam p V (next k) R (x i) ≤ B := fun k =>
      (ih k).trans (by have := mul_le_mul_of_nonneg_right (h2 k) h4; linarith)
    have h5 : ∑ k, q k * (U i (next k) + R i - byRecord lam p V (next k) R (x i)) ≤ B := by
      calc _ ≤ ∑ k, q k * B := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h3 k) (hT.1.1 k)
        _ = B := by rw [← sum_mul, hT.1.2, one_mul]
    have h6 : ∑ k, q k * (U i (next k) + R i - byRecord lam p V (next k) R (x i)) =
        ∑ k, q k * U i (next k) + R i - ∑ k, q k * byRecord lam p V (next k) R (x i) := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hT.1.2, one_mul]
    show U i (Course.chance n q next) + R i - ∑ k, q k * byRecord lam p V (next k) R (x i) ≤ B
    linarith

/-- **A record keeps the promise without a lot**, up to `G √(2 K ln N)` for `N` persons.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `hI`: there are at least two persons
* `G`, `hG`: the bound, which is positive
* `K`, `hK`, `hn`: a positive number of choices, which no way through the play exceeds
* `p`, `hp`: the lots, which are laws
* `x`: for each person, how good each end is (implicit)
* `V`: for each person, the number that the record reads, at each point of the play (implicit)
* `U`: for each person, what is promised, at each point of the play (implicit)
* `h`: the promise is as is asked
* `T`, `hT`: the play; its events have proper probabilities
* `hS`: no choice changes a number `V i` by more than `G`

The result: there is a way to choose without a lot that gives each person at least this, on average
over chance. -/
theorem Promise.kept (hI : 2 ≤ Fintype.card I) {G : ℝ} (hG : 0 < G) {K : ℕ} (hK : 0 < K)
    {p : Ahead Ω} {x : I → Ω → ℝ} {V U : I → Course Ω → ℝ} (h : Promise p x V U)
    (hp : ∀ n next, IsLaw (p n next)) {T : Course Ω} (hT : T.Ok) (hS : ∀ i, T.Steps G (V i))
    (hn : T.choices ≤ K) :
    ∃ f, Sure T f ∧ ∀ i, U i T - G * √(2 * K * Real.log (Fintype.card I)) ≤ f (x i) := by
  have hN : 0 < Real.log (Fintype.card I) := Real.log_pos (by exact_mod_cast hI)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set r := √(2 * K * Real.log (Fintype.card I)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 2 * K * Real.log (Fintype.card I) := Real.sq_sqrt (by positivity)
  set lam := r / (K * G) with hlam
  have hl : 0 < lam := by positivity
  refine ⟨byRecord lam p V T fun _ => 0, sure_byRecord .., fun i => ?_⟩
  have h1 := h.record hl hG hp hT hS (fun _ => 0) i
  have h2 : ∑ _j : I, Real.exp (lam * 0) = Fintype.card I := by simp
  rw [h2] at h1
  have h3 : (T.choices : ℝ) * (lam * G ^ 2 / 2) ≤ K * (lam * G ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have h4 : Real.log (Fintype.card I) / lam = G * r / 2 := by
    have : Real.log (Fintype.card I) = r ^ 2 / (2 * K) := by rw [hr2]; field_simp
    rw [this, hlam]
    field_simp
  have h5 : (K : ℝ) * (lam * G ^ 2 / 2) = G * r / 2 := by
    rw [hlam]
    field_simp
  rw [h4] at h1
  linarith

end Course

end SafeAgents.Constrained
