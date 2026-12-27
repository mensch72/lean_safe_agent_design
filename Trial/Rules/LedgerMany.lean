import Trial.Rules.Ledger
import Mathlib.Data.Nat.Log

/-!
# With many persons somebody can lack an amount of the order `√(n log N)`

`Ledger.lean` has a way to help that draws no lot and with which nobody lacks more than
`G √(n ln N / 2)` after `n` choices, for `N` persons and gains between `0` and `G`. This file shows
that no way to help that draws no lot does better than that by more than a constant factor.
`LedgerSharp.lean` shows that for many persons and long plays this factor goes to 1.

* `loss_many`: for each way to help that draws no lot, for `N ≥ 2` persons and `n ≥ ⌊log₂ N⌋`, there
  is a play of at most `n` choices after which somebody has got at least `G √(n ⌊log₂ N⌋) / 10` less
  than what is due.
* `loss_crowd`: if there are at least `2 ^ n` persons, somebody can lack `n G / 2` after `n`
  choices.

In these plays each choice has two actions, and the lot gives both the chance 1/2. The first theorem
uses two steps.

* Two kinds of persons (`two_kinds`). Let `d` be the difference of what the two kinds lack, in units
  of `G / 2`. Each choice moves `d` up or down by 1, and what the two kinds lack together goes up if
  `d` moves to the side that is better for the robot. So the robot gains nothing by its choice
  (`owed_next`), and what somebody lacks at the end is `G / 4` times the mean distance of a random
  walk from its start (`walk`). After `m` steps this distance is at least `√(m / 3)` (`walk_sqrt`).
* Many divisions into two kinds (`blocks`). With `N` persons there are `⌊log₂ N⌋` divisions into two
  kinds such that each combination of sides has a person. Each division gets its own block of
  choices, and some person is on the side that lacks more in every block.
-/

namespace SafeAgents.Ledger

open Finset

/-- The mean distance from 0 after a number of steps of length 1, each of them up or down with the
chance 1/2. The arguments are the number of steps and the start.

The result is a number. -/
noncomputable def walk : ℕ → ℝ → ℝ
  | 0, d => |d|
  | t + 1, d => (walk t (d + 1) + walk t (d - 1)) / 2

/-- Starts that are close to each other give mean distances that are close to each other.

* `t`: the number of steps
* `x`, `y`: the two starts

The result is the inequality. -/
theorem walk_near : ∀ (t : ℕ) (x y : ℝ), |walk t x - walk t y| ≤ |x - y|
  | 0, x, y => abs_abs_sub_abs_le x y
  | t + 1, x, y => by
    have h1 := walk_near t (x + 1) (y + 1)
    have h2 := walk_near t (x - 1) (y - 1)
    rw [add_sub_add_right_eq_sub] at h1
    rw [sub_sub_sub_cancel_right] at h2
    rw [abs_le] at h1 h2 ⊢
    simp only [walk]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A lower bound for the mean distance. For each `u` one has `a u² − 4 a³ u⁴ / 27 ≤ |u|`, and the
means of the second and the fourth power of the distance are `d² + t` and `d⁴ + 6 d² t + 3 t² − 2
t`.

* `a`, `ha`: the number `a` in the bound; it is not negative
* `t`: the number of steps
* `d`: the start

The result is the inequality for the means. -/
theorem walk_low {a : ℝ} (ha : 0 ≤ a) : ∀ (t : ℕ) (d : ℝ),
    a * (d ^ 2 + t) - 4 * a ^ 3 / 27 * (d ^ 4 + 6 * d ^ 2 * t + 3 * t ^ 2 - 2 * t) ≤ walk t d
  | 0, d => by
    have h0 := abs_nonneg d
    have h : 0 ≤ |d| * (4 / 27 * ((a * |d| - 3 / 2) ^ 2 * (a * |d| + 3))) := by positivity
    have e : |d| * (4 / 27 * ((a * |d| - 3 / 2) ^ 2 * (a * |d| + 3))) =
        |d| - a * |d| ^ 2 + 4 * a ^ 3 / 27 * (|d| ^ 2) ^ 2 := by ring
    rw [e, sq_abs] at h
    simp only [walk, Nat.cast_zero]
    linarith
  | t + 1, d => by
    have h1 := walk_low ha t (d + 1)
    have h2 := walk_low ha t (d - 1)
    simp only [walk]
    push_cast
    linarith

/-- **After `m` steps the mean distance from the start is at least `√(m / 3)`.**

* `m`: the number of steps

The result is the inequality. -/
theorem walk_sqrt (m : ℕ) : √(m / 3) ≤ walk m 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [walk]
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set r := √((m : ℝ) / 3) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have e : (m : ℝ) = 3 * r ^ 2 := by
    rw [hr, Real.sq_sqrt (by positivity)]
    ring
  have h := walk_low (a := 1 / (2 * r)) (by positivity) m 0
  have e2 : 1 / (2 * r) * ((0 : ℝ) ^ 2 + m) - 4 * (1 / (2 * r)) ^ 3 / 27 *
      (0 ^ 4 + 6 * 0 ^ 2 * m + 3 * m ^ 2 - 2 * m) = r + 1 / (9 * r) := by
    rw [e]
    field_simp
    ring
  rw [e2] at h
  have : 0 < 1 / (9 * r) := by positivity
  linarith

/-- A choice for two kinds of persons, `true` and `false`, with two actions that have the chance 1/2
each. If the action `true` is chosen, the kind `true` lacks `u + G / 4` more than before and the
kind `false` `u − G / 4` more. With the action `false` both change by the opposite amount.

* `G`: the bound for the gains
* `u`: how much the action `true` is worse for both kinds together, per kind

The result is an offer. -/
noncomputable def tilt (G u : ℝ) : Offer Bool Bool where
  lot _ := 1 / 2
  gain a j := G / 2 - (if a then 1 else -1) * (u + if j then G / 4 else -(G / 4))

/-- The gains lie between `0` and `G` if `u` is small enough.

* `G`, `u`, `h`: the bound for the gains and the number `u`, which is at most `G / 4` in size

The result is `Offer.Within`. -/
theorem tilt_within {G u : ℝ} (h : |u| ≤ G / 4) : (tilt G u).Within G := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨⟨fun _ => by norm_num [tilt], by simp [tilt]⟩, fun a j => ?_, fun a j => ?_⟩ <;>
    cases a <;> cases j <;> simp only [tilt] <;> norm_num <;> linarith

/-- The lot gives each kind `G / 2` in the mean.

* `G`, `u`: the two numbers of the choice
* `j`: the kind

The result is the equation. -/
theorem tilt_mean (G u : ℝ) (j : Bool) : (tilt G u).mean j = G / 2 := by
  simp only [Offer.mean, tilt, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- What somebody will lack at the end if `t` more choices of the right kind follow: half of what
the two kinds lack together now, plus `G / 4` times the mean distance from 0 of a walk with `t`
steps that starts at the difference of what they lack, in units of `G / 2`.

* `G`: the bound for the gains
* `w`: the way to help: the action for each record, whose first entry is the present choice
* `t`: the number of choices that follow
* `l`: the record so far

The result is a number. -/
noncomputable def owed (G : ℝ) (w : List (Offer Bool Bool) → Bool) (t : ℕ)
    (l : List (Offer Bool Bool)) : ℝ :=
  ((due l true - got w l true) + (due l false - got w l false)) / 2 +
    G / 4 * walk t (((due l true - got w l true) - (due l false - got w l false)) / (G / 2))

/-- **There is a next choice after which the robot has gained nothing**, whatever it does.

* `G`, `hG`: the bound for the gains; it is positive
* `w`: the way to help: the action for each record, whose first entry is the present choice
* `t`: the number of choices that follow after the next one
* `l`: the record so far

The result: an offer with gains between `0` and `G` after which `owed` is what it was before. -/
theorem owed_next {G : ℝ} (hG : 0 < G) (w : List (Offer Bool Bool) → Bool) (t : ℕ)
    (l : List (Offer Bool Bool)) :
    ∃ o : Offer Bool Bool, o.Within G ∧ owed G w t (o :: l) = owed G w (t + 1) l := by
  set d := ((due l true - got w l true) - (due l false - got w l false)) / (G / 2) with hd
  have hu : |G / 8 * (walk t (d - 1) - walk t (d + 1))| ≤ G / 4 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h := walk_near t (d - 1) (d + 1)
    rw [show d - 1 - (d + 1) = -2 by ring, abs_neg, abs_two] at h
    nlinarith
  refine ⟨tilt G _, tilt_within hu, ?_⟩
  set u := G / 8 * (walk t (d - 1) - walk t (d + 1)) with hu'
  have e : ∀ x : ℝ, ((due l true - got w l true) - (due l false - got w l false) +
      x * (G / 2)) / (G / 2) = d + x := fun x => by
    rw [add_div, mul_div_assoc, div_self (by positivity), mul_one]
  simp only [owed, due, got, tilt_mean, walk, ← hd]
  cases w (tilt G u :: l) with
  | true =>
    have := e 1
    simp only [tilt, Bool.false_eq_true, ite_true, ite_false]
    rw [show due l true + G / 2 - (got w l true + (G / 2 - 1 * (u + G / 4))) -
      (due l false + G / 2 - (got w l false + (G / 2 - 1 * (u + -(G / 4))))) =
        (due l true - got w l true) - (due l false - got w l false) + 1 * (G / 2) by ring,
      this, hu']
    ring
  | false =>
    have := e (-1)
    simp only [tilt, Bool.false_eq_true, ite_true, ite_false]
    rw [show due l true + G / 2 - (got w l true + (G / 2 - -1 * (u + G / 4))) -
      (due l false + G / 2 - (got w l false + (G / 2 - -1 * (u + -(G / 4))))) =
        (due l true - got w l true) - (due l false - got w l false) + -1 * (G / 2) by ring,
      this, hu', ← sub_eq_add_neg]
    ring

/-- So one can go on until the end: one of the two kinds then lacks at least `owed`.

* `G`, `hG`: the bound for the gains; it is positive
* `w`: the way to help: the action for each record, whose first entry is the present choice
* `t`: the number of choices that follow
* `l`: the record so far; the statement asks that its gains lie between `0` and `G`

The result: a record that is longer by `t` choices, and a kind that lacks this amount in it. -/
theorem owed_play {G : ℝ} (hG : 0 < G) (w : List (Offer Bool Bool) → Bool) :
    ∀ (t : ℕ) (l : List (Offer Bool Bool)), (∀ o ∈ l, o.Within G) →
      ∃ l' : List (Offer Bool Bool), (∀ o ∈ l', o.Within G) ∧ l'.length = l.length + t ∧
        ∃ j, got w l' j ≤ due l' j - owed G w t l
  | 0, l, hl => by
    refine ⟨l, hl, rfl, ?_⟩
    have e : owed G w 0 l = ((due l true - got w l true) + (due l false - got w l false)) / 2 +
        |(due l true - got w l true) - (due l false - got w l false)| / 2 := by
      simp only [owed, walk]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < G / 2 by positivity)]
      field_simp
      ring
    rw [e]
    rcases abs_cases ((due l true - got w l true) - (due l false - got w l false)) with h | h
    · exact ⟨true, by linarith [h.1]⟩
    · exact ⟨false, by linarith [h.1]⟩
  | t + 1, l, hl => by
    obtain ⟨o, ho, h⟩ := owed_next hG w t l
    obtain ⟨l', h1, h2, h3⟩ := owed_play hG w t (o :: l) fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ho
      · exact hl x hx
    exact ⟨l', h1, by rw [h2, List.length_cons]; omega, h ▸ h3⟩

/-- **Two kinds of persons**: after `m` choices one of them can lack `G / 4 · √(m / 3)`.

* `G`, `hG`: the bound for the gains; it is positive
* `m`: the number of choices
* `w`: the way to help: the action for each record, whose first entry is the present choice

The result: a play of `m` choices and a kind. -/
theorem two_kinds {G : ℝ} (hG : 0 < G) (m : ℕ) (w : List (Offer Bool Bool) → Bool) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = m ∧
      ∃ t, got w l t ≤ due l t - G / 4 * √(m / 3) := by
  obtain ⟨l, h1, h2, j, h3⟩ := owed_play hG w m [] (by simp)
  refine ⟨l, h1, by simpa using h2, j, h3.trans (sub_le_sub_left ?_ _)⟩
  have : owed G w m [] = G / 4 * walk m 0 := by simp [owed, due, got]
  rw [this]
  exact mul_le_mul_of_nonneg_left (walk_sqrt m) (by positivity)

/-- In one choice, one of two kinds of persons can lack `G / 2`: each kind gains from one action
only.

* `G`, `hG`: the bound for the gains; it is not negative
* `w`: the way to help: the action for each record, whose first entry is the present choice

The result: a play of one choice and a kind. -/
theorem one_choice {G : ℝ} (hG : 0 ≤ G) (w : List (Offer Bool Bool) → Bool) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = 1 ∧
      ∃ t, got w l t ≤ due l t - G / 2 := by
  let o : Offer Bool Bool := ⟨fun _ => 1 / 2, fun a j => if a = j then G else 0⟩
  refine ⟨[o], fun x hx => ?_, rfl, !(w [o]), ?_⟩
  · rw [List.mem_singleton.1 hx]
    refine ⟨⟨fun _ => by norm_num [o], by simp [o]⟩, fun a j => ?_, fun a j => ?_⟩ <;>
      by_cases h : a = j <;> simp [o, h, hG]
  · have : ∀ j, o.mean j = G / 2 := fun j => by
      cases j <;> simp [Offer.mean, o] <;> ring
    simp only [got, due, this]
    cases w [o] <;> simp [o]

variable {P : Type}

/-- A choice for two kinds of persons, read as a choice for many persons, each of whom belongs to
one of the kinds.

* `P`: the persons (implicit)
* `b`: the kind of each person
* `o`: the choice for two kinds

The result is an offer: each person gains what their kind gains. -/
def byBit (b : P → Bool) (o : Offer Bool Bool) : Offer Bool P where
  lot := o.lot
  gain a j := o.gain a (b j)

/-- The gains stay between `0` and `G`.

* `P`: the persons (implicit)
* `o`, `G`, `h`: the choice for two kinds and the bound for its gains
* `b`: the kind of each person

The result is `Offer.Within`. -/
theorem byBit_within {o : Offer Bool Bool} {G : ℝ} (h : o.Within G) (b : P → Bool) :
    (byBit b o).Within G :=
  ⟨h.law, fun a j => h.nonneg a (b j), fun a j => h.le a (b j)⟩

/-- What a person has got if choices for two kinds follow the record `past`: what they had got
before, plus what their kind gets if one reads the way to help as one for two kinds.

* `P`: the persons (implicit)
* `w`: the way to help: the action for each record, whose first entry is the present choice
* `b`: the kind of each person
* `past`: the record before
* `j`: the person
* `l`: the choices for two kinds that follow

The result is the equation. -/
theorem got_byBit (w : List (Offer Bool P) → Bool) (b : P → Bool) (past : List (Offer Bool P))
    (j : P) : ∀ l : List (Offer Bool Bool), got w (l.map (byBit b) ++ past) j =
      got w past j + got (fun l => w (l.map (byBit b) ++ past)) l (b j)
  | [] => by simp [got]
  | o :: l => by
    simp only [List.map_cons, List.cons_append, got]
    rw [got_byBit w b past j l, add_assoc]
    rfl

/-- What is due to a person if choices for two kinds follow the record `past`.

* `P`: the persons (implicit)
* `b`: the kind of each person
* `past`: the record before
* `j`: the person
* `l`: the choices for two kinds that follow

The result is the equation. -/
theorem due_byBit (b : P → Bool) (past : List (Offer Bool P)) (j : P) :
    ∀ l : List (Offer Bool Bool), due (l.map (byBit b) ++ past) j = due past j + due l (b j)
  | [] => by simp [due]
  | o :: l => by
    simp only [List.map_cons, List.cons_append, due]
    rw [due_byBit b past j l, add_assoc]
    rfl

/-- **Several divisions into two kinds, one after the other.** Each division gets `m` choices.

* `P`: the persons (implicit)
* `G`, `x`, `m`, `h`: the bound for the gains, a loss and a number of choices such that each way to
  help two kinds of persons can meet `m` choices after which one of the kinds lacks `x`
* `w`: the way to help: the action for each record, whose first entry is the present choice
* `bit`: for each number `i` a division of the persons into two kinds
* `k`: how many divisions are used

The result: a play of `k m` choices and a side of each division such that everybody who is on these
sides in the first `k` divisions lacks `k x`. -/
theorem blocks {G x : ℝ} {m : ℕ} (h : ∀ w : List (Offer Bool Bool) → Bool,
      ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = m ∧
        ∃ t, got w l t ≤ due l t - x)
    (w : List (Offer Bool P) → Bool) (bit : ℕ → P → Bool) : ∀ k : ℕ,
      ∃ l : List (Offer Bool P), (∀ o ∈ l, o.Within G) ∧ l.length = k * m ∧
        ∃ t : ℕ → Bool, ∀ j, (∀ i < k, bit i j = t i) → got w l j ≤ due l j - k * x
  | 0 => ⟨[], by simp, by simp, fun _ => true, fun j _ => by simp [got, due]⟩
  | k + 1 => by
    obtain ⟨past, h1, h2, t, h3⟩ := blocks h w bit k
    obtain ⟨l, hl, hm, s, hs⟩ := h fun l => w (l.map (byBit (bit k)) ++ past)
    refine ⟨l.map (byBit (bit k)) ++ past, fun o ho => ?_, ?_, Function.update t k s,
      fun j hj => ?_⟩
    · rcases List.mem_append.1 ho with ho | ho
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
        exact byBit_within (hl o' ho') _
      · exact h1 o ho
    · rw [List.length_append, List.length_map, Nat.succ_mul, hm, h2, add_comm]
    · have a := h3 j fun i hi => by
        rw [hj i (by omega), Function.update_of_ne (by omega)]
      have b := hj k (by omega)
      rw [Function.update_self] at b
      rw [got_byBit, due_byBit, b]
      push_cast
      linarith

/-- With at least `2 ^ k` persons there are `k` divisions such that each combination of sides has a
person. So somebody lacks `k x`.

* `P`: the persons (implicit)
* `[Fintype P]`: there are finitely many
* `k`, `hN`: the number of divisions; there are at least `2 ^ k` persons
* `G`, `x`, `m`, `h`: the bound for the gains, a loss and a number of choices such that each way to
  help two kinds of persons can meet `m` choices after which one of the kinds lacks `x`
* `w`: the way to help: the action for each record, whose first entry is the present choice

The result: a play of `k m` choices and a person. -/
theorem loss_blocks [Fintype P] {k : ℕ} (hN : 2 ^ k ≤ Fintype.card P) {G x : ℝ} {m : ℕ}
    (h : ∀ w : List (Offer Bool Bool) → Bool, ∃ l : List (Offer Bool Bool),
      (∀ o ∈ l, o.Within G) ∧ l.length = m ∧ ∃ t, got w l t ≤ due l t - x)
    (w : List (Offer Bool P) → Bool) : ∃ l : List (Offer Bool P), (∀ o ∈ l, o.Within G) ∧
      l.length = k * m ∧ ∃ j, got w l j ≤ due l j - k * x := by
  classical
  have hc : Fintype.card (Fin k → Bool) ≤ Fintype.card P := by simpa using hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨l, h1, h2, t, h3⟩ := blocks h w
    (fun i j => if h : i < k then Function.invFun e j ⟨i, h⟩ else true) k
  refine ⟨l, h1, h2, e fun i => t i, h3 _ fun i hi => ?_⟩
  rw [dite_eq_left hi, Function.leftInverse_invFun e.injective]

/-- **Very many persons**: if there are at least `2 ^ n` of them, somebody can lack `n G / 2` after
`n` choices.

* `P`: the persons (implicit)
* `[Fintype P]`: there are finitely many
* `n`, `hN`: the number of choices; there are at least `2 ^ n` persons
* `G`, `hG`: the bound for the gains; it is not negative
* `w`: the way to help: the action for each record, whose first entry is the present choice

The result: a play of `n` choices and a person. -/
theorem loss_crowd [Fintype P] {n : ℕ} (hN : 2 ^ n ≤ Fintype.card P) {G : ℝ} (hG : 0 ≤ G)
    (w : List (Offer Bool P) → Bool) : ∃ l : List (Offer Bool P), (∀ o ∈ l, o.Within G) ∧
      l.length = n ∧ ∃ j, got w l j ≤ due l j - n * G / 2 := by
  obtain ⟨l, h1, h2, j, h3⟩ := loss_blocks hN (one_choice hG) w
  exact ⟨l, h1, by simpa using h2, j, h3.trans (le_of_eq (by ring))⟩

/-- **The loss grows with the number of persons**: whatever way to help the robot follows, if it
draws no lot, there is a play of at most `n` choices after which somebody has got at least `G √(n
⌊log₂ N⌋) / 10` less than what is due, where `N` is the number of persons.

* `P`: the persons (implicit)
* `[Fintype P]`: there are finitely many
* `hN`: there are at least two persons
* `G`, `hG`: the bound for the gains; it is positive
* `w`: the way to help: the action for each record, whose first entry is the present choice
* `n`, `hn`: the number of choices; it is at least `⌊log₂ N⌋`

The result: such a play and such a person. -/
theorem loss_many [Fintype P] (hN : 2 ≤ Fintype.card P) {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool P) → Bool) {n : ℕ} (hn : Nat.log 2 (Fintype.card P) ≤ n) :
    ∃ l : List (Offer Bool P), (∀ o ∈ l, o.Within G) ∧ l.length ≤ n ∧
      ∃ j, got w l j ≤ due l j - G * √(n * Nat.log 2 (Fintype.card P)) / 10 := by
  set k := Nat.log 2 (Fintype.card P) with hk
  have k0 : 0 < k := Nat.log_pos (by norm_num) hN
  obtain ⟨l, h1, h2, j, h3⟩ :=
    loss_blocks (Nat.pow_log_le_self 2 (by omega)) (two_kinds hG (n / k)) w
  refine ⟨l, h1, h2.le.trans (Nat.mul_div_le n k), j, h3.trans (sub_le_sub_left ?_ _)⟩
  have m0 : 0 < n / k := Nat.div_pos hn k0
  have hlt : (n : ℝ) ≤ 2 * (k * (n / k : ℕ)) := by
    have a := Nat.lt_mul_div_succ n k0
    have b : k * (n / k + 1) ≤ 2 * (k * (n / k)) := by nlinarith
    exact_mod_cast (a.le.trans b)
  have k1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : √(n * k) ≤ 10 / 4 * (k * √((n / k : ℕ) / 3)) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have : 0 ≤ (k : ℝ) ^ 2 * (n / k : ℕ) := by positivity
    linarith [mul_le_mul_of_nonneg_right hlt k1]
  calc G * √(n * k) / 10 ≤ G * (10 / 4 * (k * √((n / k : ℕ) / 3))) / 10 := by gcongr
    _ = k * (G / 4 * √((n / k : ℕ) / 3)) := by ring

end SafeAgents.Ledger
