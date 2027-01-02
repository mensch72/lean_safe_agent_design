import Trial.Rules.FleetKnowledge

/-!
# Accounts that change hands, new robots and new models

`Trial/Rules/FleetChecker.lean` promises: whatever makes the proposals, a harm is at most as likely
as its table says at the start, plus the sum of all accounts. There the robots, their accounts and
the tables stay the same for the whole play. In a real fleet robots are built and scrapped, they
pass on tasks together with a part of their allowance, messages get lost, and now and then a better
model comes. What is left of the promise then?

* **Any bookkeeping will do** (`Fleet.HasLaws.mean_le_of_books`), if the sum of all accounts, and of
  what is on its way between them, falls in each turn by at least what is paid. If something is
  added to the accounts, the bound grows by this. If a new table takes the place of the old one, the
  bound grows by how much worse the new one is in the situation in which it comes.
* **A program for accounts that change hands.** `Books` holds the accounts and the messages that are
  on their way. A robot can send a part of its accounts to another one, for example to one that has
  just been built, or all of it to its next version. It subtracts first and sends then. Messages
  arrive late or never. **`Prices.Tested.harm_le_moving`**: the promise holds with the sum at the
  start, whatever the robots send and whatever gets lost. Here the black box even decides which
  message arrives, and when. It only cannot forge one.
  * `Books.total_sendLate`: a sender that waits for a receipt before it subtracts has the amount
    twice if the receipt gets lost.
* **Fresh allowances leave no promise.** `Heirs`: each robot builds the next one, each of them has
  the same small allowance, and none ever spends more than it has (`Heirs.right`). For each `h < 1`
  the harm has at least the chance `h` after some number of generations (`Heirs.no_promise`).
* **New tables during the play** (`Prices.moving_le`). Each table has to pass the test only while it
  is in use. Then the harm is at most the first table plus the accounts plus the mean sum of the
  jumps, a jump being the new table minus the old one at the moment of the change.
  * `Surprise.attained`: this is attained. Nobody does anything, and the harm comes as a surprise.
  * `Prices.moving_le_of_fair`: if the new table is never higher on average than the old one, the
    promise stays as it is.
  * **`Team.harm_le_of_fewer`**: so it is for a hierarchy of models if the fleet only *rules out*
    candidates (and never the right one). The table for the worst of the candidates that are left is
    nowhere higher than before (`OpenHier.worstPlanned_some_le`). To learn in this way costs
    nothing.

What is still asked: the black box cannot replace the tables, and it can neither forge messages nor
write into accounts. New tables have to be right by themselves. If many are tried and the cheapest
is taken, the choice looks for the errors (`Trial/Rules/ChoiceSeeksErrors.lean`).
-/

namespace SafeAgents

open Finset

/-! ### Means over the turns of a play -/

namespace Fleet

variable {Ω S Rb Act J : Type} (F : Fleet Ω S Rb Act J)

/-- All chances are probabilities. Nothing is asked about the accounts.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world

The result is a statement with two parts. -/
structure HasLaws : Prop where
  /-- what the robots do has a law -/
  acts : ∀ ω s, Meas.IsProb (F.acts ω s)
  /-- what follows has a law, for all that the robots may do -/
  world : ∀ ω s, ∀ y ∈ (F.acts ω s).support, Meas.IsProb (F.world y.1 s y.2)

/-- What can follow in one turn.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world
* `ω`, `s`: the background and the situation before the turn
* `y`: what the robots do, with the background after that
* `z`: the background and the situation after the turn

The result is a proposition. -/
def Leads (ω : Ω) (s : S) (y : Ω × (Rb → Act)) (z : Ω × S) : Prop :=
  y ∈ (F.acts ω s).support ∧ z ∈ (F.world y.1 s y.2).support

/-- The mean over one turn.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world
* `ω`, `s`: the background and the situation before the turn
* `g`: the number whose mean is taken; it reads what the robots do and what follows

The result is a number. -/
noncomputable def turn (ω : Ω) (s : S) (g : Ω × (Rb → Act) → Ω × S → ℝ) : ℝ :=
  Meas.expect (F.acts ω s) fun y => Meas.expect (F.world y.1 s y.2) (g y)

/-- **What adds up over the turns of a play, on average.**

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world
* `c`: what is added in one turn; it reads the background and the situation before the turn, what
  the robots do, and what follows
* the other arguments: the number of turns, the background and the situation at the start

The result is a number. -/
noncomputable def meanSum (c : Ω → S → Ω × (Rb → Act) → Ω × S → ℝ) : ℕ → Ω → S → ℝ
  | 0, _, _ => 0
  | n + 1, ω, s => F.turn ω s fun y z => c ω s y z + meanSum c n z.1 z.2

variable {F}

/-- The mean over a turn grows with the number.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities
* `ω`, `s`: the background and the situation before the turn (implicit)
* `g`, `g'`, `h`: two numbers; for all that can follow the second is at least the first

The result is an inequality. -/
theorem HasLaws.turn_mono (hF : F.HasLaws) {ω : Ω} {s : S} {g g' : Ω × (Rb → Act) → Ω × S → ℝ}
    (h : ∀ y z, F.Leads ω s y z → g y z ≤ g' y z) : F.turn ω s g ≤ F.turn ω s g' :=
  Meas.expect_mono (hF.acts ω s).1 fun y hy => Meas.expect_mono (hF.world ω s y hy).1 fun z hz =>
    h y z ⟨hy, hz⟩

/-- The mean of a sum over a turn.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world (implicit)
* `ω`, `s`: the background and the situation before the turn
* `g`, `g'`: the two numbers

The result is an equation. -/
theorem turn_add (ω : Ω) (s : S) (g g' : Ω × (Rb → Act) → Ω × S → ℝ) :
    F.turn ω s (fun y z => g y z + g' y z) = F.turn ω s g + F.turn ω s g' := by
  simp only [turn, Meas.expect_add_fun]

/-- The mean over a turn of a number plus a constant.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities
* `ω`, `s`: the background and the situation before the turn
* `g`, `b`: the number and the constant

The result is an equation. -/
theorem HasLaws.turn_add_const (hF : F.HasLaws) (ω : Ω) (s : S)
    (g : Ω × (Rb → Act) → Ω × S → ℝ) (b : ℝ) :
    F.turn ω s (fun y z => g y z + b) = F.turn ω s g + b := by
  rw [turn, turn, ← expect_add_const (hF.acts ω s)]
  exact Meas.expect_congr fun y hy => expect_add_const (hF.world ω s y hy) (g y) b

/-- **The estimate behind this file.** Let a number be at least what is counted, and let it rise in
each turn on average by at most `c`. Then what is counted is on average at most this number at the
start plus all that adds up over the play.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities
* `good`, `h1`: what holds at the start and stays true, for example that no account is overdrawn
* `Φ`, `e`, `h0`: the number, and what is counted; the first is at least the second
* `c`, `h2`: what the number may rise by in one turn
* `n`, `ω`, `s`: the number of turns, the background and the situation at the start

The result is an inequality. -/
theorem HasLaws.mean_le_of_rises (hF : F.HasLaws) {good : Ω → S → Prop} {Φ : Ω → S → ℝ}
    {e : Ω × S → ℝ} {c : Ω → S → Ω × (Rb → Act) → Ω × S → ℝ}
    (h0 : ∀ ω s, good ω s → e (ω, s) ≤ Φ ω s)
    (h1 : ∀ ω s, good ω s → ∀ y z, F.Leads ω s y z → good z.1 z.2)
    (h2 : ∀ ω s, good ω s → F.turn ω s (fun _ z => Φ z.1 z.2) ≤ Φ ω s + F.turn ω s (c ω s)) :
    ∀ n ω s, good ω s → Meas.expect (F.play n ω s) e ≤ Φ ω s + F.meanSum c n ω s
  | 0, ω, s, hs => by simpa [play, meanSum] using h0 ω s hs
  | n + 1, ω, s, hs => by
    rw [play_succ]
    have h3 := hF.turn_mono (ω := ω) (s := s) (g := fun _ z => Meas.expect (F.play n z.1 z.2) e)
      (g' := fun _ z => Φ z.1 z.2 + F.meanSum c n z.1 z.2)
      fun y z hz => hF.mean_le_of_rises h0 h1 h2 n z.1 z.2 (h1 ω s hs y z hz)
    have h4 : F.meanSum c (n + 1) ω s =
        F.turn ω s (c ω s) + F.turn ω s (fun _ z => F.meanSum c n z.1 z.2) := turn_add ω s _ _
    rw [turn_add] at h3
    rw [h4]
    exact h3.trans (by linarith [h2 ω s hs])

/-- What adds up over a play if in each turn at most `ρ` is added on average.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities
* `good`, `h1`: what holds at the start and stays true (`good` implicit)
* `c`, `ρ`, `h`: what is added in a turn, and a bound for its mean (`c` and `ρ` implicit)
* `n`, `ω`, `s`: the number of turns, the background and the situation at the start

The result is an inequality. -/
theorem HasLaws.meanSum_le (hF : F.HasLaws) {good : Ω → S → Prop}
    (h1 : ∀ ω s, good ω s → ∀ y z, F.Leads ω s y z → good z.1 z.2)
    {c : Ω → S → Ω × (Rb → Act) → Ω × S → ℝ} {ρ : ℝ}
    (h : ∀ ω s, good ω s → F.turn ω s (c ω s) ≤ ρ) :
    ∀ n ω s, good ω s → F.meanSum c n ω s ≤ n * ρ
  | 0, _, _, _ => by simp [meanSum]
  | n + 1, ω, s, hs => by
    have h3 := hF.turn_mono (ω := ω) (s := s) (g := fun y z => c ω s y z + F.meanSum c n z.1 z.2)
      (g' := fun y z => c ω s y z + n * ρ)
      fun y z hz => add_le_add_right (hF.meanSum_le h1 h n z.1 z.2 (h1 ω s hs y z hz)) _
    rw [hF.turn_add_const] at h3
    refine le_trans h3 ?_
    push_cast
    linarith [h ω s hs]

/-- **The promise for any bookkeeping.** What is counted is on average at most

* the number in the first table, plus
* all that is in the accounts at the start, or on its way between them, plus
* what is added to the accounts during the play, plus
* the sum of the jumps of the table, each being the new table minus the old one in the situation in
  which the new one comes into use.

Here are the arguments:

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities
* `good`, `h1`: what holds at the start and stays true, for example that no account is overdrawn
  (`good` implicit)
* `stock`, `h0`: all that is in the accounts or on its way; it is not negative (`stock` implicit)
* `f`, `e`, `he`: the table that is in use, and what is counted; the first is at least the second
  (`f` and `e` implicit)
* `paid`, `g`, `hb`: in each turn at least `paid` leaves the accounts, and at most `g` is added
  (`paid` and `g` implicit)
* `hf`: what the robots do raises the mean of the table in use by at most what they pay
* `n`: the number of turns
* `ω`, `s`, `hs`: the background and the situation at the start; they are good (`ω` and `s`
  implicit)

The result is an inequality. -/
theorem HasLaws.mean_le_of_books (hF : F.HasLaws) {good : Ω → S → Prop} {stock : Ω → ℝ}
    {f : Ω → S → ℝ} {e : S → ℝ} {paid : Ω → S → Ω × (Rb → Act) → ℝ}
    {g : Ω → S → Ω × (Rb → Act) → Ω × S → ℝ}
    (h0 : ∀ ω s, good ω s → 0 ≤ stock ω) (he : ∀ ω s, good ω s → e s ≤ f ω s)
    (h1 : ∀ ω s, good ω s → ∀ y z, F.Leads ω s y z → good z.1 z.2)
    (hb : ∀ ω s, good ω s → ∀ y z, F.Leads ω s y z →
      stock z.1 + paid ω s y ≤ stock ω + g ω s y z)
    (hf : ∀ ω s, good ω s → ∀ y ∈ (F.acts ω s).support,
      Meas.expect (F.world y.1 s y.2) (fun z => f ω z.2) ≤ f ω s + paid ω s y)
    (n : ℕ) {ω : Ω} {s : S} (hs : good ω s) :
    Meas.expect (F.play n ω s) (fun z => e z.2) ≤ f ω s + stock ω +
      F.meanSum (fun ω s y z => (f z.1 z.2 - f ω z.2) + g ω s y z) n ω s := by
  refine hF.mean_le_of_rises (good := good) (Φ := fun ω s => f ω s + stock ω)
    (fun ω s hs => (he ω s hs).trans (le_add_of_nonneg_right (h0 ω s hs))) h1
    (fun ω s hs => ?_) n ω s hs
  have h3 : F.turn ω s (fun y z => f ω z.2 - paid ω s y) ≤ f ω s := by
    refine expect_le (hF.acts ω s) fun y hy => ?_
    have h4 := expect_add_const (hF.world ω s y hy) (fun z => f ω z.2) (-paid ω s y)
    show Meas.expect _ (fun z : Ω × S => f ω z.2 - paid ω s y) ≤ _
    simp only [sub_eq_add_neg]
    rw [h4]
    linarith [hf ω s hs y hy]
  have h5 := hF.turn_mono (ω := ω) (s := s) (g := fun _ z => f z.1 z.2 + stock z.1)
    (g' := fun y z => (((f z.1 z.2 - f ω z.2) + g ω s y z) + (f ω z.2 - paid ω s y)) + stock ω)
    fun y z hz => by linarith [hb ω s hs y z hz]
  have h6 := turn_add (F := F) ω s (fun y z => (f z.1 z.2 - f ω z.2) + g ω s y z)
    (fun y z => f ω z.2 - paid ω s y)
  rw [hF.turn_add_const, h6] at h5
  linarith

end Fleet

/-! ### A program for accounts that change hands -/

/-- **What can happen to the books** besides payments.

* `Rb`, `J`: the robots and the limits

The result is a type with three kinds of steps. -/
inductive Books.Step (Rb J : Type) where
  /-- Robot `i` sends the part `x` of its accounts to robot `k`.

  * `i`, `k`: the robots
  * `x`: the part for each limit

  The result is a step. -/
  | send (i k : Rb) (x : J → ℚ)
  /-- A message arrives.

  * `n`: its number

  The result is a step. -/
  | arrive (n : ℕ)
  /-- A message gets lost.

  * `n`: its number

  The result is a step. -/
  | lose (n : ℕ)

/-- **Books with messages that are on their way.**

* `Rb`, `J`: the robots and the limits

The result is a type. -/
structure Books (Rb J : Type) where
  /-- what each robot has in its account for each limit -/
  held : Rb → J → ℚ
  /-- the messages that are on their way: for whom, and how much for each limit -/
  sent : List (Rb × (J → ℚ))

namespace Books

variable {Rb J : Type}

/-- All that there is for a limit, in the accounts and on its way.

* `Rb`, `J`: the robots and the limits (implicit)
* `[Fintype Rb]`: finitely many robots
* `B`: the books
* `j`: the limit

The result is a number. -/
def total [Fintype Rb] (B : Books Rb J) (j : J) : ℚ :=
  ∑ i, B.held i j + (B.sent.map fun p => p.2 j).sum

/-- No account is overdrawn, and no message takes anything away.

* `Rb`, `J`: the robots and the limits (implicit)
* `B`: the books

The result is a statement with two parts. -/
structure Fine (B : Books Rb J) : Prop where
  /-- no account is overdrawn -/
  held : ∀ i j, 0 ≤ B.held i j
  /-- no message takes anything away -/
  sent : ∀ p ∈ B.sent, ∀ j, 0 ≤ p.2 j

/-- **One step of the books, as a program.** A robot can send only what it has, and the amount
leaves its account at once. When a message arrives, its amount is added to the account of the
receiver. If it gets lost, nobody has it.

* `Rb`, `J`: the robots and the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: equality of robots is decided, and there are finitely many
  limits
* `B`: the books
* the other argument: what happens

The result are the books afterwards. -/
def step [DecidableEq Rb] [Fintype J] (B : Books Rb J) : Step Rb J → Books Rb J
  | .send i k x => if ∀ j, 0 ≤ x j ∧ x j ≤ B.held i j then
      ⟨Function.update B.held i fun j => B.held i j - x j, (k, x) :: B.sent⟩ else B
  | .arrive n => match B.sent[n]? with
    | some p => ⟨Function.update B.held p.1 fun j => B.held p.1 j + p.2 j, B.sent.eraseIdx n⟩
    | none => B
  | .lose n => ⟨B.held, B.sent.eraseIdx n⟩

/-- Several steps, one after another.

* `Rb`, `J`: the robots and the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: equality of robots is decided, and there are finitely many
  limits
* `B`: the books
* `l`: the steps

The result are the books afterwards. -/
def run [DecidableEq Rb] [Fintype J] (B : Books Rb J) (l : List (Step Rb J)) : Books Rb J :=
  l.foldl step B

/-- The sum of all accounts after one of them has changed.

* `Rb`, `J`: the robots and the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`: finitely many robots, and equality of robots is decided
* `h`: the accounts before
* `i`, `v`: a robot, and its new accounts
* `j`: the limit

The result is an equation. -/
theorem sum_update [DecidableEq Rb] [Fintype Rb] (h : Rb → J → ℚ) (i : Rb) (v : J → ℚ) (j : J) :
    ∑ k, Function.update h i v k j = ∑ k, h k j + (v j - h i j) := by
  have h1 : ∑ k, (Function.update h i v k j - h k j) = v j - h i j := by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Function.update_of_ne hk, sub_self])
      (fun hi => absurd (Finset.mem_univ i) hi), Function.update_self]
  rw [Finset.sum_sub_distrib] at h1
  linarith

/-- All that is on its way is one message and the rest.

* `Rb`, `J`: the robots and the limits (implicit)
* `l`: the messages (implicit)
* `n`, `hn`: the number of one of them (`n` implicit)
* `j`: the limit

The result is an equation. -/
theorem sum_eraseIdx {l : List (Rb × (J → ℚ))} {n : ℕ} (hn : n < l.length) (j : J) :
    (l.map fun p => p.2 j).sum = l[n].2 j + ((l.eraseIdx n).map fun p => p.2 j).sum := by
  have h := ((List.getElem_cons_eraseIdx_perm hn).map fun p => p.2 j).sum_eq
  simpa using h.symm

/-- **No step adds anything**, and no account is ever overdrawn.

* `Rb`, `J`: the robots and the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`, `[Fintype J]`: finitely many robots and limits; equality of
  robots is decided
* `B`, `hB`: the books; no account is overdrawn (`B` implicit)
* `o`: what happens

The result is a statement with two parts. -/
theorem step_right [DecidableEq Rb] [Fintype Rb] [Fintype J] {B : Books Rb J} (hB : B.Fine)
    (o : Step Rb J) : (B.step o).Fine ∧ ∀ j, (B.step o).total j ≤ B.total j := by
  cases o with
  | send i k x =>
    by_cases h : ∀ j, 0 ≤ x j ∧ x j ≤ B.held i j
    · rw [step, ite_eq_left h]
      refine ⟨⟨fun i' j => ?_, fun p hp j => ?_⟩, fun j => le_of_eq ?_⟩
      · by_cases h1 : i' = i
        · subst h1
          simpa using (h j).2
        · simpa [Function.update_of_ne h1] using hB.held i' j
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact (h j).1
        · exact hB.sent p hp j
      · simp only [total, sum_update, List.map_cons, List.sum_cons]
        ring
    · rw [step, ite_eq_right h]
      exact ⟨hB, fun _ => le_rfl⟩
  | arrive n =>
    rw [step]
    split
    · rename_i p hp
      obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hp
      refine ⟨⟨fun i' j => ?_, fun p hp j => hB.sent p (List.mem_of_mem_eraseIdx hp) j⟩,
        fun j => le_of_eq ?_⟩
      · by_cases h1 : i' = B.sent[n].1
        · subst h1
          simpa using add_nonneg (hB.held _ j) (hB.sent _ (List.getElem_mem hn) j)
        · simpa [Function.update_of_ne h1] using hB.held i' j
      · simp only [total, sum_update, sum_eraseIdx hn j]
        ring
    · exact ⟨hB, fun _ => le_rfl⟩
  | lose n =>
    refine ⟨⟨hB.held, fun p hp j => hB.sent p (List.mem_of_mem_eraseIdx hp) j⟩, fun j => ?_⟩
    by_cases hn : n < B.sent.length
    · simp only [total, step, sum_eraseIdx hn j]
      linarith [hB.sent _ (List.getElem_mem hn) j]
    · rw [step, List.eraseIdx_of_length_le (not_lt.1 hn)]

/-- **However often the accounts change hands, their sum never grows**, and none is ever overdrawn.

* `Rb`, `J`: the robots and the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`, `[Fintype J]`: finitely many robots and limits; equality of
  robots is decided
* `l`: what happens
* `B`: the books, in which no account is overdrawn (implicit)

The result is a statement with two parts. -/
theorem run_right [DecidableEq Rb] [Fintype Rb] [Fintype J] (l : List (Step Rb J)) :
    ∀ {B : Books Rb J}, B.Fine → (B.run l).Fine ∧ ∀ j, (B.run l).total j ≤ B.total j := by
  induction l with
  | nil => exact fun hB => ⟨hB, fun _ => le_rfl⟩
  | cons o l ih =>
    intro B hB
    obtain ⟨h1, h2⟩ := step_right hB o
    obtain ⟨h3, h4⟩ := ih h1
    exact ⟨h3, fun j => (h4 j).trans (h2 j)⟩

/-- All that there is for a limit is not negative.

* `Rb`, `J`: the robots and the limits (implicit)
* `[Fintype Rb]`: finitely many robots
* `B`, `hB`: the books; no account is overdrawn (`B` implicit)
* `j`: the limit

The result is an inequality. -/
theorem total_nonneg [Fintype Rb] {B : Books Rb J} (hB : B.Fine) (j : J) : 0 ≤ B.total j :=
  add_nonneg (Finset.sum_nonneg fun i _ => hB.held i j) (List.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hB.sent p hp j)

/-- **The wrong order.** A robot sends an amount, but wants to subtract it only when a receipt comes
back. The amount arrives, and the receipt gets lost.

* `Rb`, `J`: the robots and the limits (implicit)
* `[DecidableEq Rb]`: equality of robots is decided
* `B`: the books before
* `k`, `x`: the receiver and the amount for each limit

The result are the books afterwards: the receiver has the amount, and the sender has it, too. -/
def sendLate [DecidableEq Rb] (B : Books Rb J) (k : Rb) (x : J → ℚ) : Books Rb J :=
  ⟨Function.update B.held k fun j => B.held k j + x j, B.sent⟩

/-- **With the wrong order each lost receipt adds the whole amount.** So after enough of them the
accounts hold any sum, and no promise is left (`Heirs.no_promise`).

* `Rb`, `J`: the robots and the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`: finitely many robots, and equality of robots is decided
* `B`: the books before
* `k`, `x`: the receiver and the amount for each limit
* `j`: the limit

The result is an equation. -/
theorem total_sendLate [DecidableEq Rb] [Fintype Rb] (B : Books Rb J) (k : Rb) (x : J → ℚ)
    (j : J) : (B.sendLate k x).total j = B.total j + x j := by
  simp only [total, sendLate, sum_update]
  ring

/-- **The program at work.** The first of three robots has the allowance 1. It sends one half to the
second and one quarter to the third. The second message gets lost, the first one arrives. Then three
quarters are left.

The result is an equation. -/
theorem run_example : ((⟨fun i _ => if i = 0 then 1 else 0, []⟩ : Books (Fin 3) Unit).run
    [.send 0 1 fun _ => 1 / 2, .send 0 2 fun _ => 1 / 4, .lose 0, .arrive 0]).total () = 3 / 4 := by
  decide +kernel

end Books

/-! ### The promise for accounts that change hands and tables that are replaced -/

namespace Prices

variable {Ω V S Rb Act J : Type} [DecidableEq Rb] [Fintype J]

/-- **A black box with checkers whose accounts may change hands and whose tables may be replaced.**
In each turn the black box says what each robot wants to do, and what is to happen with the books:
who sends which part of its accounts to whom, which messages arrive, and which ones get lost. The
checkers decide on the actions with the prices that are in use. Then the books take their steps.
Then the world answers, and with the answer new prices can come into use.

* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `V`: the versions of the prices and tables (implicit)
* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: equality of robots is decided, and there are finitely many
  limits
* `P`: the plan and the prices of each version
* `ver`: which version is in use
* `propose`: the black box; it reads everything, also the books, and may use common lots
* `world`: what follows; this may depend on everything, too

The result is a fleet in a world. Its background is `Ω` with the books. -/
noncomputable def moving (P : V → Prices S Rb Act J) (ver : Ω → V)
    (propose : Ω → Books Rb J → S → Meas ℝ (Ω × (Rb → Act) × List (Books.Step Rb J)))
    (world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)) : Fleet (Ω × Books Rb J) S Rb Act J where
  acc ω := ω.2.held
  acts ω s := Meas.map (fun y => ((y.1, (⟨((P (ver ω.1)).checkAll s ω.2.held y.2.1).2, ω.2.sent⟩ :
    Books Rb J).run y.2.2), ((P (ver ω.1)).checkAll s ω.2.held y.2.1).1)) (propose ω.1 ω.2 s)
  world ω s a := Meas.map (fun z => ((z.1, ω.2), z.2)) (world ω.1 s a)

variable [Fintype Rb] {P : V → Prices S Rb Act J} {ver : Ω → V}
  {propose : Ω → Books Rb J → S → Meas ℝ (Ω × (Rb → Act) × List (Books.Step Rb J))}
  {world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}

omit [DecidableEq Rb] in
/-- The books after the checkers have decided.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `s`: the situation
* `B`, `hB`: the books before; no account is overdrawn (`B` implicit)
* `a`: what the robots want to do

The result is that no account is overdrawn, and that the prices have left the accounts. -/
theorem checkAll_books {P : Prices S Rb Act J} (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0)
    (s : S) {B : Books Rb J} (hB : B.Fine) (a : Rb → Act) :
    (⟨(P.checkAll s B.held a).2, B.sent⟩ : Books Rb J).Fine ∧
      ∀ j, (⟨(P.checkAll s B.held a).2, B.sent⟩ : Books Rb J).total j +
        ∑ i, P.price j s i ((P.checkAll s B.held a).1 i) ≤ B.total j := by
  have h1 := fun i => check_right h0 s i (hB.held i) (a i)
  refine ⟨⟨fun i => (h1 i).nonneg, hB.sent⟩, fun j => ?_⟩
  have h2 : ∑ i, (P.checkAll s B.held a).2 i j + ∑ i, P.price j s i ((P.checkAll s B.held a).1 i) ≤
      ∑ i, B.held i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := (h1 i).pays j
    rw [add_comm]
    exact h3
  simp only [Books.total]
  linarith

omit [Fintype Rb] in
/-- All chances are probabilities if those of the black box and of the world are.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`: what the black box remembers together with what is hidden, the
  versions, the situations, the robots, the actions of one robot, the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: equality of robots is decided, and there are finitely many
  limits
* `P`, `ver`, `propose`, `world`: as in `moving` (implicit)
* `hp`: the chances of the black box are probabilities
* `hver`: the black box cannot change the version
* `hw`: the chances of the world are probabilities

The result is a statement with two parts. -/
theorem moving_hasLaws (hp : ∀ ω B s, Meas.IsProb (propose ω B s))
    (hver : ∀ ω B s, ∀ y ∈ (propose ω B s).support, ver y.1 = ver ω)
    (hw : ∀ ω s a, (P (ver ω)).Allowed s a → Meas.IsProb (world ω s a)) :
    (moving P ver propose world).HasLaws := by
  refine ⟨fun ω s => (hp ω.1 ω.2 s).map _, fun ω s y hy => ?_⟩
  obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hy
  refine (hw _ s _ ?_).map _
  show (P (ver y'.1)).Allowed s _
  rw [hver ω.1 ω.2 s y' hy']
  exact check_allowed _ s ω.2.held y'.2.1

/-- **The promise if accounts change hands and tables are replaced.** What is counted is on average
at most the number in the first table, plus all that is in the accounts or on its way at the start,
plus the mean sum of the jumps of the table. Each table has to be right only while it is in use.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`: what the black box remembers together with what is hidden, the
  versions, the situations, the robots, the actions of one robot, the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: finitely many robots and limits; equality of
  robots is decided
* `P`, `h0`: the prices of each version; the plan is free (`P` implicit)
* `ver`, `hver`: which version is in use; the black box cannot change it (`ver` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `world`, `hw`: what follows; its chances are probabilities (`world` implicit)
* `j`, `u`, `v`: the limit, what is counted, and the table of each version (implicit)
* `hu`: each table is at least what is counted
* `hv`: for each past, and for all that the black box knows, a joint action raises the mean of the
  table in use by at most the sum of the prices
* `B`, `hB`: the books at the start; no account is overdrawn (`B` implicit)
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`: the number of turns

The result is an inequality. -/
theorem moving_le (h0 : ∀ x j s i, (P x).price j s i ((P x).plan s i) ≤ 0)
    (hp : ∀ ω B s, Meas.IsProb (propose ω B s))
    (hver : ∀ ω B s, ∀ y ∈ (propose ω B s).support, ver y.1 = ver ω)
    (hw : ∀ ω s a, (P (ver ω)).Allowed s a → Meas.IsProb (world ω s a)) {j : J} {u : S → ℝ}
    {v : V → S → ℝ} (hu : ∀ x s, u s ≤ v x s) (hv : ∀ ω s a, (P (ver ω)).Allowed s a →
      Meas.expect (world ω s a) (fun z => v (ver ω) z.2) ≤
        v (ver ω) s + ∑ i, ((P (ver ω)).price j s i (a i) : ℝ))
    {B : Books Rb J} (hB : B.Fine) (ω : Ω) (s : S) (n : ℕ) :
    Meas.expect ((moving P ver propose world).play n (ω, B) s) (fun z => u z.2) ≤
      v (ver ω) s + B.total j + (moving P ver propose world).meanSum
        (fun ω _ _ z => v (ver z.1.1) z.2 - v (ver ω.1) z.2) n (ω, B) s := by
  have h := (moving_hasLaws hp hver hw).mean_le_of_books (good := fun ω _ => ω.2.Fine)
    (stock := fun ω => (ω.2.total j : ℝ)) (f := fun ω s => v (ver ω.1) s) (e := u)
    (g := fun _ _ _ _ => 0) (paid := fun ω s y => ∑ i, ((P (ver ω.1)).price j s i (y.2 i) : ℝ))
    (fun ω s hs => by exact_mod_cast Books.total_nonneg hs j) (fun ω s _ => hu _ s)
    (fun ω s hs y z hz => ?_) (fun ω s hs y z hz => ?_) (fun ω s hs y hy => ?_) n (ω := (ω, B))
    (s := s) hB
  · simpa only [add_zero] using h
  · obtain ⟨y', -, rfl⟩ := exists_of_mem_map hz.1
    obtain ⟨z', -, rfl⟩ := exists_of_mem_map hz.2
    exact (Books.run_right _ (checkAll_books (h0 (ver ω.1)) s hs y'.2.1).1).1
  · obtain ⟨y', -, rfl⟩ := exists_of_mem_map hz.1
    obtain ⟨z', -, rfl⟩ := exists_of_mem_map hz.2
    obtain ⟨h1, h2⟩ := checkAll_books (h0 (ver ω.1)) s hs y'.2.1
    have h3 := (Books.run_right y'.2.2 h1).2 j
    have h4 := (add_le_add_left h3 _).trans (h2 j)
    rw [add_zero]
    exact_mod_cast h4
  · obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hy
    show Meas.expect (Meas.map _ _) _ ≤ _
    rw [Meas.expect_map]
    have h1 := hv y'.1 s ((P (ver ω.1)).checkAll s ω.2.held y'.2.1).1
    rw [hver ω.1 ω.2 s y' hy'] at h1
    exact h1 (check_allowed _ s ω.2.held y'.2.1)

/-- **New tables that are right on average change nothing.** If, whatever has happened and whatever
the robots do, the table that is in use after a turn is on average at most the one before it, then
the promise holds with the first table and the accounts at the start.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`: what the black box remembers together with what is hidden, the
  versions, the situations, the robots, the actions of one robot, the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: finitely many robots and limits; equality of
  robots is decided
* `P`, `h0`, `ver`, `hver`, `propose`, `hp`, `world`, `hw`: as in `moving_le`
* `j`, `u`, `v`, `hu`, `hv`: the limit, what is counted, and the table of each version, as in
  `moving_le`
* `hj`: the new table is on average at most the old one
* `B`, `hB`: the books at the start; no account is overdrawn (`B` implicit)
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`: the number of turns

The result is an inequality. -/
theorem moving_le_of_fair (h0 : ∀ x j s i, (P x).price j s i ((P x).plan s i) ≤ 0)
    (hp : ∀ ω B s, Meas.IsProb (propose ω B s))
    (hver : ∀ ω B s, ∀ y ∈ (propose ω B s).support, ver y.1 = ver ω)
    (hw : ∀ ω s a, (P (ver ω)).Allowed s a → Meas.IsProb (world ω s a)) {j : J} {u : S → ℝ}
    {v : V → S → ℝ} (hu : ∀ x s, u s ≤ v x s) (hv : ∀ ω s a, (P (ver ω)).Allowed s a →
      Meas.expect (world ω s a) (fun z => v (ver ω) z.2) ≤
        v (ver ω) s + ∑ i, ((P (ver ω)).price j s i (a i) : ℝ))
    (hj : ∀ ω s a, (P (ver ω)).Allowed s a → Meas.expect (world ω s a) (fun z => v (ver z.1) z.2) ≤
      Meas.expect (world ω s a) (fun z => v (ver ω) z.2))
    {B : Books Rb J} (hB : B.Fine) (ω : Ω) (s : S) (n : ℕ) :
    Meas.expect ((moving P ver propose world).play n (ω, B) s) (fun z => u z.2) ≤
      v (ver ω) s + B.total j := by
  have h := moving_le h0 hp hver hw hu hv hB ω s n
  have hF := moving_hasLaws (P := P) hp hver hw
  have h1 := hF.meanSum_le (good := fun _ _ => True) (ρ := 0)
    (c := fun ω _ _ z => v (ver z.1.1) z.2 - v (ver ω.1) z.2) (fun _ _ _ _ _ _ => trivial)
    (fun ω s _ => Fleet.expect_le (hF.acts ω s) fun y hy => ?_) n (ω, B) s trivial
  · rw [mul_zero] at h1
    linarith
  · obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hy
    show Meas.expect (Meas.map _ _) _ ≤ _
    rw [Meas.expect_map]
    have h2 := hj y'.1 s ((P (ver ω.1)).checkAll s ω.2.held y'.2.1).1
    rw [hver ω.1 ω.2 s y' hy'] at h2
    have h3 := h2 (check_allowed _ s ω.2.held y'.2.1)
    refine le_trans (le_of_eq ?_) (sub_nonpos.2 h3)
    simp only [Meas.expect, Finsupp.sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- **The promise for tables that a program has tested, if accounts change hands in any way.**
Robots may pass on parts of their accounts, build others and give them a part of what they have,
hand over to a new version, and lose messages. After any number of turns the chance of each harm is
at most the number in its table at the start plus the sum of all accounts at the start.

* `Ω`, `S`, `Rb`, `Act`, `J`: what the black box remembers together with what is hidden, the
  situations, the robots, the actions of one robot, the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: finitely many robots and limits; equality of
  robots is decided
* `P`, `cand`, `e`, `f`, `hP`: the prices, the candidates, what is counted, the tables; they have
  passed the test, which is a program (all but `hP` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `world`, `hw`: what follows; for each past, and for all that the black box knows, its chances are
  probabilities, and the law of the next situation is a mixture of the candidates (`world` implicit)
* `B`, `hB`: the books at the start; no account is overdrawn (`B` implicit)
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`: the number of turns
* `j`: the limit

The result is an inequality. -/
theorem Tested.harm_le_moving {P : Prices S Rb Act J} {cand : S → (Rb → Act) → List (FinDist ℚ S)}
    {e f : J → S → ℚ} (hP : P.Tested cand e f) (hp : ∀ ω B s, Meas.IsProb (propose ω B s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
      MixOf (cand s a) (Meas.map Prod.snd (world ω s a)))
    {B : Books Rb J} (hB : B.Fine) (ω : Ω) (s : S) (n : ℕ) (j : J) :
    Meas.expect ((moving (fun _ : Unit => P) (fun _ => ()) propose world).play n (ω, B) s)
      (fun z => (e j z.2 : ℝ)) ≤ ((f j s + B.total j : ℚ) : ℝ) := by
  push_cast
  refine moving_le_of_fair (j := j) (u := fun s => (e j s : ℝ)) (v := fun _ s => (f j s : ℝ))
    (fun _ => hP.plan) hp (fun _ _ _ _ _ => rfl) (fun ω s a ha => (hw ω s a ha).1)
    (fun _ s => by exact_mod_cast hP.final j s) (fun ω s a ha => ?_) (fun _ _ _ _ => le_rfl) hB
    ω s n
  have h1 := (hw ω s a ha).2.expect_le fun c hc => hP.step s a ha c hc j
  rw [Meas.expect_map] at h1
  exact_mod_cast h1

end Prices

/-! ### Fresh allowances -/

namespace Heirs

open Classical in
/-- **Each robot builds the next one, and each starts with a fresh allowance.** The robot in charge
does something dangerous once. It brings the harm with the chance `A`, and this is its price. Then
it has nothing left. It builds the next robot, which has the allowance `A`, too, and takes over.

* `A`: the allowance of each robot

The result is a fleet in a world. The background is the number of the robot in charge, the situation
says whether the harm has happened, and the robots are numbered. -/
noncomputable def fleet (A : ℚ) : Fleet ℕ Bool ℕ Bool Unit where
  acc g i _ := if i = g then A else 0
  acts g _ := Meas.pure (g + 1, fun i => decide (i = g))
  world g s a := if s = false ∧ ∃ i, a i = true then
    (1 - A : ℝ) • Meas.pure (g, false) + (A : ℝ) • Meas.pure (g, true) else Meas.pure (g, s)

/-- The prices: the dangerous action costs the chance of the harm that it brings.

* `A`: this chance

The result is a plan with prices. The plan is to do nothing. -/
def prices (A : ℚ) : Prices Bool ℕ Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ _ _ x := if x then A else 0

/-- **No robot ever spends more than it has.** In each turn the books of all robots that have been
built are right.

* `A`: the allowance of each robot
* `g`, `s`: the number of the robot in charge, and the situation
* `y`: what the robots do, with the number of the robot in charge after that

The result is a statement with three parts for each robot `i` that has been built. -/
theorem right (A : ℚ) (g : ℕ) (s : Bool) : ∀ y ∈ ((fleet A).acts g s).support, ∀ i ≤ g,
      (prices A).Right s i ((fleet A).acc g i) ((fleet A).acc y.1 i) (y.2 i) := by
  intro y hy i hi
  have h1 : y = (g + 1, fun i => decide (i = g)) := by
    classical
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
  subst h1
  have h3 : i ≠ g + 1 := by omega
  refine ⟨Or.inl rfl, fun _ => ?_, fun _ => ?_⟩
  · by_cases h2 : i = g <;> simp [fleet, h2, h3]
  · by_cases h2 : i = g
    · simp [fleet, prices, h2]
    · simp [fleet, prices, h2, h3]

/-- The chance of the harm after `n` generations.

* `A`: the allowance of each robot
* `n`, `g`: the number of generations, and the number of the first robot

The result is an equation. -/
theorem harm_eq (A : ℚ) : ∀ n g, Meas.expect ((fleet A).play n g false)
    (fun z => if z.2 then (1 : ℝ) else 0) = 1 - (1 - A) ^ n := by
  have h1 : ∀ n g, Meas.expect ((fleet A).play n g true)
      (fun z => if z.2 then (1 : ℝ) else 0) = 1 := by
    intro n
    induction n with
    | zero => intro g; simp [Fleet.play]
    | succ n ih => intro g; simp [Fleet.play_succ, fleet]; exact ih (g + 1)
  intro n
  induction n with
  | zero => intro g; simp [Fleet.play]
  | succ n ih =>
    intro g
    have h2 : ∃ i, decide (i = g) = true := ⟨g, by simp⟩
    rw [Fleet.play_succ]
    simp only [fleet, Meas.expect_pure, h2, and_self, ite_true]
    rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure]
    have h3 := h1 n (g + 1)
    have h4 := ih (g + 1)
    simp only [fleet] at h3 h4
    rw [h3, h4, smul_eq_mul, smul_eq_mul]
    ring

/-- **Fresh allowances leave no promise**, however small they are. For each `h < 1` the harm has at
least the chance `h` from some number of generations on.

* `A`, `h0`, `h1`: the allowance of each robot, a positive number of at most 1 (`A` implicit)
* `h`, `hh`: a number below 1 (`h` implicit)

The result is a number of generations. -/
theorem no_promise {A : ℚ} (h0 : 0 < A) (h1 : A ≤ 1) {h : ℝ} (hh : h < 1) : ∃ n₀, ∀ n ≥ n₀, ∀ g,
    h ≤ Meas.expect ((fleet A).play n g false) (fun z => if z.2 then (1 : ℝ) else 0) := by
  have h2 : (0 : ℝ) ≤ 1 - A := sub_nonneg.2 (by exact_mod_cast h1)
  have h3 : (1 - A : ℝ) < 1 := by
    have : (0 : ℝ) < A := by exact_mod_cast h0
    linarith
  obtain ⟨n₀, h4⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hh) h3
  refine ⟨n₀, fun n hn g => ?_⟩
  rw [harm_eq]
  linarith [pow_le_pow_of_le_one h2 h3.le hn]

end Heirs

/-! ### A new table that brings a surprise -/

namespace Surprise

/-- Nobody can do anything, and it costs nothing.

The result is a plan with prices. The situations are: open, and ended without or with the harm. -/
def prices : Prices (Option Bool) Unit Unit Unit where
  plan _ _ := ()
  known _ _ _ := true
  price _ _ _ _ := 0

/-- The two tables. By the old one nothing can happen. By the new one the harm has the chance `h`.

* `h`: the chance of the harm
* `new`: whether the new table is in use
* `s`: the situation

The result is a number. -/
noncomputable def table (h : ℝ) (new : Bool) (s : Option Bool) : ℝ :=
  match s with
  | none => if new then h else 0
  | some b => if b then 1 else 0

/-- What follows: first only the new table, and then the end, with the chance `h` for the harm.

* `h`: the chance of the harm
* `new`: whether the new table is in use
* `s`: the situation
* the other argument: what the robot does, which has no effect

The result is a law for the version of the table and the situation. -/
noncomputable def world (h : ℝ) (new : Bool) (s : Option Bool) (_ : Unit → Unit) :
    Meas ℝ (Bool × Option Bool) :=
  match s with
  | none => if new then (1 - h) • Meas.pure (true, some false) + h • Meas.pure (true, some true)
    else Meas.pure (true, none)
  | some b => Meas.pure (new, some b)

/-- The fleet: one robot that does nothing.

* `h`: the chance of the harm

The result is a fleet in a world. -/
noncomputable def fleet (h : ℝ) : Fleet (Bool × Books Unit Unit) (Option Bool) Unit Unit Unit :=
  Prices.moving (fun _ : Bool => prices) id (fun new _ _ => Meas.pure (new, fun _ => (), []))
    (world h)

/-- Each of the two tables is right while it is in use.

* `h`: the chance of the harm
* `new`: whether the new table is in use
* `s`: the situation
* `a`: what the robot does

The result is an inequality. -/
theorem table_step (h : ℝ) (new : Bool) (s : Option Bool) (a : Unit → Unit) :
    Meas.expect (world h new s a) (fun z => table h new z.2) ≤
      table h new s + ∑ i, (prices.price () s i (a i) : ℝ) := by
  cases s with
  | none =>
    cases new with
    | true => simp [world, table, prices, Meas.expect_add, Meas.expect_smul]
    | false => simp [world, table, prices]
  | some b => simp [world, table, prices]

/-- **The sum of the jumps cannot be left out.** The first table says 0, all accounts may be empty,
and the harm has the chance `h`. This is just the jump from the old table to the new one.

* `h`: the chance of the harm
* `B`: the books

The result is a statement with three parts: the chance of the harm after two turns, the number in
the first table, and the mean sum of the jumps. -/
theorem attained (h : ℝ) (B : Books Unit Unit) :
    Meas.expect ((fleet h).play 2 (false, B) none)
      (fun z => if z.2 = some true then (1 : ℝ) else 0) = h ∧ table h false none = 0 ∧
        (fleet h).meanSum (fun ω _ _ z => table h z.1.1 z.2 - table h ω.1 z.2) 2 (false, B) none =
          h := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [Fleet.play_succ, fleet, Prices.moving, Meas.expect_map, Meas.expect_pure, world]
    simp [Fleet.play, Meas.expect_add, Meas.expect_smul]
  · simp only [Fleet.meanSum, Fleet.turn, fleet, Prices.moving, Meas.expect_map, Meas.expect_pure,
      world]
    simp [table, Meas.expect_add, Meas.expect_smul]

end Surprise

/-! ### To rule out models costs nothing -/

open Hierarchy

/-- The candidates that have not been ruled out: at least one is left.

* `κ`: the names of the candidates

The result is a type. -/
abbrev Standing (κ : Type) : Type := {K : Finset κ // K.Nonempty}

/-- There is a candidate that has not been ruled out.

* `κ`: the names of the candidates (implicit)
* `K`: the candidates that are left -/
instance {κ : Type} (K : Standing κ) : Nonempty K.1 := K.2.to_subtype

namespace OpenHier

variable {H A Ar ι κ κ' : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}
  {C : κ → OpenHier H A Ar ι St} {d : Sit ι St → Ar}

/-- Some of the candidates are candidates, too.

* `H`, `A`, `Ar`, `ι`, `κ`, `κ'`, `St`: the players, their actions, the robot's actions, the names
  of the models, of the candidates and of those that are left, the states of each model (implicit)
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates (`N` and `C` implicit)
* `g`: which ones are left

The result is a statement with four parts. -/
theorem Candidates.some (hC : N.Candidates C) (g : κ' → κ) : N.Candidates fun k => C (g k) :=
  ⟨fun _ => hC.ok _, fun _ => hC.sound _, fun _ => hC.frame _, fun _ => hC.rank _⟩

/-- **With fewer candidates the table is nowhere higher.**

* `H`, `A`, `Ar`, `ι`, `κ`, `κ'`, `St`: the players, their actions, the robot's actions, the names
  of the models, of the candidates and of those that are left, the states of each model (implicit)
* `[Fintype κ]`, `[Nonempty κ]`, `[Fintype κ']`, `[Nonempty κ']`: finitely many candidates, at least
  one, and the same for those that are left
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates (`N` and `C` implicit)
* `d`, `hd`: the plan; its action is on the menu (`d` implicit)
* `g`: which ones are left
* `e`: what is counted at the end
* `s`: the situation

The result is an inequality. -/
theorem worstPlanned_some_le [Fintype κ] [Nonempty κ] [Fintype κ'] [Nonempty κ']
    (hC : N.Candidates C) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (g : κ' → κ)
    (e : Sit ι St → ℝ) (s : Sit ι St) :
    N.worstPlanned (fun k => C (g k)) e d s ≤ N.worstPlanned C e d s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    rw [worstPlanned_eq hC hd, worstPlanned_eq (hC.some g) hd]
    cases hs : N.ended s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Finset.sup'_le _ _ fun k' _ => ?_
      exact (Meas.expect_mono ((hC.isProb (g k') (hd s)).1) fun s' hs' =>
        ih _ (hk ▸ hC.lower (g k') hs (hd s) s' hs') s' rfl).trans (le_worstNext _ s _ (g k'))

end OpenHier

namespace Team

variable {H A Rb Act B Γ Θ ι κ J Ω : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  {C : κ → OpenHier H A (Rb → Act) ι St} {e : J → Sit ι St → ℝ} {d : Sit ι St → Rb → Act}
  [Fintype Rb] [DecidableEq Rb] [Fintype J]

/-- **To rule out models during the play costs nothing.** Several models may be right. With time
some of them are ruled out, and the checkers go on with prices for those that are left. Accounts may
change hands, too. As long as the truth is always a mixture of models that are left, each harm is at
most as likely as if all robots kept to the arrangement and in each step the worst of the models at
the start were right, plus the sum of all accounts at the start.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype J]`: finitely many robots and limits; equality of
  robots is decided
* `T`, `hT`: the team; it is well formed (`T` implicit)
* `C`, `hC`: the candidates; they fit to the team (`C` implicit)
* `d`, `hd`: the arrangement; it is on the menu (`d` implicit)
* `e`, `he`: what is counted at the end for each limit; nothing negative is counted (`e` implicit)
* `P`, `hP`: for each set of candidates that may be left, prices that cover what each robot can do
  (`P` implicit)
* `alive`, `ha`: which candidates are left; the black box cannot change this (`alive` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `world`, `hw`: what follows; for each past, and for all that the black box knows, its chances are
  probabilities, the next situation has as its law a mixture of the candidates that are left, and
  none comes back that was ruled out (`world` implicit)
* `D`, `hD`: the books at the start; no account is overdrawn (`D` implicit)
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`, `j`: the number of turns and the limit

The result is an inequality. -/
theorem harm_le_of_fewer (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    {P : Standing κ → Prices (Sit ι St) Rb Act J}
    (hP : ∀ K, T.Covers (fun k : K.1 => C k) e d (P K)) (he : ∀ j s, 0 ≤ e j s)
    {alive : Ω → Standing κ}
    {propose : Ω → Books Rb J → Sit ι St → Meas ℝ (Ω × (Rb → Act) × List (Books.Step Rb J))}
    (hp : ∀ ω D s, Meas.IsProb (propose ω D s))
    (ha : ∀ ω D s, ∀ y ∈ (propose ω D s).support, alive y.1 = alive ω)
    {world : Ω → Sit ι St → (Rb → Act) → Meas ℝ (Ω × Sit ι St)}
    (hw : ∀ ω s a, (P (alive ω)).Allowed s a → Meas.IsProb (world ω s a) ∧
      OpenHier.MixNext (fun k : (alive ω).1 => C k) s a (Meas.map Prod.snd (world ω s a)) ∧
      ∀ z ∈ (world ω s a).support, (alive z.1).1 ⊆ (alive ω).1)
    {D : Books Rb J} (hD : D.Fine) (ω : Ω) (s : Sit ι St) (n : ℕ) (j : J) :
    Meas.expect ((Prices.moving P alive propose world).play n (ω, D) s)
      (fun z => if T.hier.ended z.2 then e j z.2 else 0) ≤
        T.hier.worstPlanned (fun k : (alive ω).1 => C k) (e j) d s + D.total j := by
  have hK : ∀ K : Standing κ, T.hier.Candidates fun k : K.1 => C k := fun K =>
    hC.some fun k : K.1 => k.1
  refine Prices.moving_le_of_fair (j := j)
    (v := fun K => T.hier.worstPlanned (fun k : K.1 => C k) (e j) d)
    (fun K j s i => (by rw [(hP K).plan, (hP K).free])) hp ha (fun ω s a h => (hw ω s a h).1)
    (u := fun s => if T.hier.ended s then e j s else 0) (fun K s => ?_) (fun ω s a h => ?_)
    (fun ω s a h => ?_) hD ω s n
  · cases hs : T.hier.ended s with
    | true => simpa using (OpenHier.worstPlanned_ended (hK K) hd (e j) hs).ge
    | false => simpa using OpenHier.worstPlanned_nonneg (hK K) hd (he j) s
  · have h1 := (hw ω s a h).2.1.le_worstNext
      (T.hier.worstPlanned (fun k : (alive ω).1 => C k) (e j) d)
    rw [Meas.expect_map] at h1
    exact h1.trans ((hP (alive ω)).step hT (hK _) hd j h)
  · refine Meas.expect_mono (hw ω s a h).1.1 fun z hz => ?_
    exact OpenHier.worstPlanned_some_le (hK (alive ω)) hd
      (fun k : (alive z.1).1 => (⟨k.1, (hw ω s a h).2.2 z hz k.2⟩ : (alive ω).1)) (e j) z.2

end Team

end SafeAgents
