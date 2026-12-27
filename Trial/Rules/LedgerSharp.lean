import Trial.Rules.LedgerMany

/-!
# The exact constant of the least loss with a record

In each choice there is a lot over the actions of the robot, and each action gives each person a
gain between 0 and `G`. The robot does not draw the lot. It keeps a record of what was due to each
person on average (`due`) and of what they have really got (`got`). With `N` persons and `n` choices
it can make sure that nobody loses more than `G √(n ln N / 2)` (`ledger_loss` in `Ledger.lean`). By
`LedgerMany.lean` no smaller order than `√(n ln N)` is possible. This file shows that the factor
`√(1/2)` is the least one, too.

* `loss_sharp`, **`loss_log`: whatever the robot does without a lot, there is a play with `n`
  choices in which some person loses at least `G √(n ln N / 2) (1 − 5/√(2 ln N) − 2 ln N / n)`.**
* `loss_limit`: so the least loss is `G √(n ln N / 2)` up to a factor. This factor goes to 1 if `N`
  grows and `n` grows faster than `ln N`.
* **`least_factor`: the robot can promise a loss of at most `c G √(n ln N)` for all `N` and `n` if
  and only if `c ≥ √(1/2)`.**

For a fixed number of persons the least loss is smaller. Its constant is not settled here.

## The proof

Count what a person lacks in units of `G/2` (`lacks`). Let each choice have two actions with the
chance 1/2 each. A person lacks a unit more after one of them and a unit less after the other one
(`sway`). If the robot tossed a coin in every choice, what a person lacks would go up and down like
a random walk. With many persons some of these walks go far up. The robot sees what each action
brings, so it can try to avoid this. But the offers can be made such that this does not help.

* `spread f m x` is the mean of the number `f` after `m` steps of a random walk from `x`. Here `f`
  is the square of the part above a bound `b` (`excess`).
* `even_steps`: there is an offer after which the sum of these means over all persons is the same,
  whichever action the robot takes. Go through the persons one after the other and choose for each
  one which action is the good one, such that the two sums stay close to each other (`signs`). The
  person who counts most comes last. A step of the right size, at most 1, makes the two sums equal.
* `debt_next`: so the sum of the means falls by at most 1 in each choice. This is due to the one
  person with a smaller step.
* `spread_excess`: at the beginning each of the means is at least `3/4 n exp(−a²/2 − 2a)`, for a
  bound `b` near `(a − 3) √n`. This comes from a comparison with a random walk that has a drift
  (`spread_low`).
* So if there are enough persons, the sum is still positive at the end, and somebody lacks more than
  `b`.
-/

namespace SafeAgents
namespace Ledger
open Finset Filter Topology

/-- **The mean of a number after some steps of a random walk.** Each step goes up by 1 or down by 1,
with the chance 1/2 each.

* `f`: the number at the end, as a function of the place there

The result is a function of the number of steps and of the place at the beginning. -/
noncomputable def spread (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | m + 1, x => (spread f m (x + 1) + spread f m (x - 1)) / 2

/-- The square of the part of a number above a bound. It is 0 if the number is below the bound.

* `b`: the bound
* `x`: the number

The result is a number that is not negative. -/
noncomputable def excess (b x : ℝ) : ℝ := max 0 (x - b) ^ 2

/-- Three properties of a function of the place. The proof uses nothing else of it as long as the
play goes on.

* `f`: the function

The result: it has these properties. -/
structure Gentle (f : ℝ → ℝ) : Prop where
  /-- It has no jumps. -/
  cont : Continuous f
  /-- It never falls. -/
  mono : Monotone f
  /-- The mean after a step of size 1, up or down with the same chance, is at most `1 − s²` above
  the mean after a step of size `s`. -/
  bend : ∀ x s, |s| ≤ 1 → f (x + 1) + f (x - 1) - 2 * (1 - s ^ 2) ≤ f (x + s) + f (x - s)

/-- The third property for the squared excess over 0, for steps that are not negative.

* `y`: the place (implicit)
* `s`, `h0`, `h1`: the smaller step, between 0 and 1

The result is the inequality. -/
theorem excess_bend {y s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    max 0 (y + 1) ^ 2 + max 0 (y - 1) ^ 2 - 2 * (1 - s ^ 2) ≤
      max 0 (y + s) ^ 2 + max 0 (y - s) ^ 2 := by
  have h2 : 0 ≤ (1 - s) * (1 + s) := mul_nonneg (by linarith) (by linarith)
  rcases le_total (y + 1) 0 with a | a
  · rw [max_eq_left a, max_eq_left (by linarith : y - 1 ≤ 0)]
    have := sq_nonneg (max 0 (y + s))
    have := sq_nonneg (max 0 (y - s))
    nlinarith
  rw [max_eq_right a]
  rcases le_total 0 (y - 1) with b | b
  · rw [max_eq_right b, max_eq_right (by linarith : 0 ≤ y + s),
      max_eq_right (by linarith : 0 ≤ y - s)]
    nlinarith
  rw [max_eq_left b]
  rcases le_total 0 (y - s) with c | c
  · rw [max_eq_right c, max_eq_right (by linarith : 0 ≤ y + s)]
    nlinarith [sq_nonneg (y - 1)]
  rw [max_eq_left c]
  rcases le_total 0 (y + s) with d | d
  · rw [max_eq_right d]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 1 + s - 2 * y)]
  · rw [max_eq_left d]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

/-- The squared excess over a bound has the three properties.

* `b`: the bound

The result: `Gentle`. -/
theorem excess_gentle (b : ℝ) : Gentle (excess b) where
  cont := (continuous_const.max (continuous_id.sub continuous_const)).pow 2
  mono x y h := pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2
  bend x s hs := by
    have key : ∀ t, 0 ≤ t → t ≤ 1 → excess b (x + 1) + excess b (x - 1) - 2 * (1 - t ^ 2) ≤
        excess b (x + t) + excess b (x - t) := fun t h0 h1 => by
      have := excess_bend (y := x - b) h0 h1
      unfold excess
      rwa [show x + 1 - b = x - b + 1 by ring, show x - 1 - b = x - b - 1 by ring,
        show x + t - b = x - b + t by ring, show x - t - b = x - b - t by ring]
    rcases le_total 0 s with h | h
    · exact key s h (le_of_abs_le hs)
    · have := key (-s) (by linarith) (by linarith [neg_le_of_abs_le hs])
      rw [neg_sq, ← sub_eq_add_neg, sub_neg_eq_add] at this
      linarith

/-- If a function has the three properties, so has its mean after some steps.

* `f`, `hf`: a function with the three properties
* `m`: the number of steps

The result: `Gentle`. -/
theorem spread_gentle {f : ℝ → ℝ} (hf : Gentle f) : ∀ m, Gentle (spread f m)
  | 0 => hf
  | m + 1 => by
    have ih := spread_gentle hf m
    refine ⟨?_, fun x y h => ?_, fun x s hs => ?_⟩
    · exact ((ih.cont.comp (continuous_id.add continuous_const)).add
        (ih.cont.comp (continuous_id.sub continuous_const))).div_const 2
    · have h1 := ih.mono (by linarith : x + 1 ≤ y + 1)
      have h2 := ih.mono (by linarith : x - 1 ≤ y - 1)
      show (_ + _) / 2 ≤ (_ + _) / 2
      linarith
    · have h1 := ih.bend (x + 1) s hs
      have h2 := ih.bend (x - 1) s hs
      show (spread f m (x + 1 + 1) + spread f m (x + 1 - 1)) / 2 +
        (spread f m (x - 1 + 1) + spread f m (x - 1 - 1)) / 2 - 2 * (1 - s ^ 2) ≤
          (spread f m (x + s + 1) + spread f m (x + s - 1)) / 2 +
            (spread f m (x - s + 1) + spread f m (x - s - 1)) / 2
      rw [show x + s + 1 = x + 1 + s by ring, show x + s - 1 = x - 1 + s by ring,
        show x - s + 1 = x + 1 - s by ring, show x - s - 1 = x - 1 - s by ring]
      linarith

variable {P : Type}

/-- **Signs that keep a sum small**: numbers between 0 and `B` can get signs such that their sum
lies between `-B` and `B`.

* `P`: the persons (implicit)
* `T`: some of the persons
* `d`, `h`: a number for each of them, between 0 and `B`
* `B`, `hB`: the bound, not negative

The result: the signs `e`, each of them 1 or -1. -/
theorem signs (T : Finset P) {d : P → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ j ∈ T, 0 ≤ d j ∧ d j ≤ B) :
    ∃ e : P → ℝ, (∀ j, e j = 1 ∨ e j = -1) ∧ |∑ j ∈ T, e j * d j| ≤ B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simpa using hB⟩
  | insert i T hi ih =>
    obtain ⟨e, h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨h3, h4⟩ := h i (mem_insert_self _ _)
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    have key : ∀ x : ℝ, (∑ j ∈ insert i T, (if j = i then x else e j) * d j) =
        x * d i + ∑ j ∈ T, e j * d j := fun x => by
      rw [sum_insert hi, ite_eq_left rfl]
      congr 1
      exact sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_of_not_mem hj hi)]
    rcases le_total 0 (∑ j ∈ T, e j * d j) with h7 | h7
    · refine ⟨fun j => if j = i then -1 else e j, fun j => ?_, ?_⟩
      · show (if j = i then (-1 : ℝ) else e j) = 1 ∨ (if j = i then (-1 : ℝ) else e j) = -1
        split_ifs
        · exact Or.inr rfl
        · exact h1 j
      · rw [key, abs_le]
        constructor <;> linarith
    · refine ⟨fun j => if j = i then 1 else e j, fun j => ?_, ?_⟩
      · show (if j = i then (1 : ℝ) else e j) = 1 ∨ (if j = i then (1 : ℝ) else e j) = -1
        split_ifs
        · exact Or.inl rfl
        · exact h1 j
      · rw [key, abs_le]
        constructor <;> linarith

/-- **Steps that make both directions equal**: each person has a step of size at most 1, and the sum
over all persons is the same if all go their step up as if all go it down. All steps but one have
the size 1.

* `P`: the persons (implicit)
* `[Fintype P]`: there are finitely many persons
* `[Nonempty P]`: there is a person
* `f`, `hf`: a function with the three properties
* `D`: the place of each person

The result: the steps. The second statement about them says that together they miss at most 1. -/
theorem even_steps [Fintype P] [Nonempty P] {f : ℝ → ℝ} (hf : Gentle f) (D : P → ℝ) :
    ∃ s : P → ℝ, (∀ j, |s j| ≤ 1) ∧ ∑ j, (1 - s j ^ 2) ≤ 1 ∧
      ∑ j, f (D j + s j) = ∑ j, f (D j - s j) := by
  classical
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => f (D j + 1) - f (D j - 1)) univ_nonempty
  have d0 : ∀ j, 0 ≤ f (D j + 1) - f (D j - 1) := fun j =>
    sub_nonneg.2 (hf.mono (by linarith))
  obtain ⟨e, h1, h2⟩ := signs (univ.erase i) (d0 i) fun j _ => ⟨d0 j, hi j (mem_univ _)⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ j ∈ univ.erase i, e j * (f (D j + 1) - f (D j - 1)) := ⟨_, rfl⟩
  rw [← hv] at h2
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have hc : ContinuousOn (fun t : ℝ => f (D i + t) - f (D i - t)) (Set.Icc (-1) 1) :=
    ((hf.cont.comp (continuous_const.add continuous_id)).sub
      (hf.cont.comp (continuous_const.sub continuous_id))).continuousOn
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
    (show -v ∈ Set.Icc (f (D i + -1) - f (D i - -1)) (f (D i + 1) - f (D i - 1)) by
      rw [← sub_eq_add_neg, sub_neg_eq_add]
      constructor <;> linarith)
  have ht' : f (D i + t) - f (D i - t) = -v := ht'
  refine ⟨fun j => if j = i then t else e j, fun j => ?_, ?_, ?_⟩
  · show |if j = i then t else e j| ≤ 1
    split_ifs
    · exact abs_le.2 ht
    · rcases h1 j with h | h <;> rw [h] <;> norm_num
  · have h5 : ∀ j ∈ univ.erase i, 1 - (if j = i then t else e j) ^ 2 = 0 := fun j hj => by
      rw [ite_eq_right (ne_of_mem_erase hj)]
      rcases h1 j with h | h <;> rw [h] <;> norm_num
    have h6 : 1 - (if i = i then t else e i) ^ 2 = 1 - t ^ 2 := by rw [ite_eq_left rfl]
    show ∑ j, (1 - (if j = i then t else e j) ^ 2) ≤ 1
    rw [← add_sum_erase _ _ (mem_univ i), sum_eq_zero h5, h6, add_zero]
    nlinarith [sq_nonneg t]
  · have h6 : f (D i + if i = i then t else e i) - f (D i - if i = i then t else e i) = -v := by
      rw [ite_eq_left rfl, ht']
    show ∑ j, f (D j + if j = i then t else e j) = ∑ j, f (D j - if j = i then t else e j)
    rw [← sub_eq_zero, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i), h6, hv,
      neg_add_eq_zero]
    refine (sum_congr rfl fun j hj => ?_).symm
    rw [ite_eq_right (ne_of_mem_erase hj)]
    rcases h1 j with h | h <;> rw [h]
    · ring
    · rw [← sub_eq_add_neg, sub_neg_eq_add]
      ring

/-- An offer with two actions that have the chance 1/2 each. With the step `s` a person gets `G/2 (1
− s)` from the action `true` and `G/2 (1 + s)` from the other one.

* `P`: the persons (implicit)
* `G`: the greatest gain
* `s`: the step of each person, between -1 and 1

The result is the offer. -/
noncomputable def sway (G : ℝ) (s : P → ℝ) : Offer Bool P where
  lot _ := 1 / 2
  gain a j := G / 2 * (1 - (if a then 1 else -1) * s j)

/-- This offer is a lot over gains between 0 and `G`.

* `P`: the persons (implicit)
* `G`, `hG`: the greatest gain, not negative
* `s`, `hs`: the step of each person, of size at most 1

The result: `Within`. -/
theorem sway_within {G : ℝ} (hG : 0 ≤ G) {s : P → ℝ} (hs : ∀ j, |s j| ≤ 1) :
    (sway G s).Within G := by
  have h : ∀ a j, 0 ≤ (1 - (if a = true then (1 : ℝ) else -1) * s j) ∧
      (1 - (if a = true then (1 : ℝ) else -1) * s j) ≤ 2 := fun a j => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hs j)
    cases a <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> constructor <;> linarith
  refine ⟨⟨fun _ => by simp [sway], by simp [sway]⟩, fun a j => ?_, fun a j => ?_⟩
  · exact mul_nonneg (by linarith) (h a j).1
  · have := mul_le_mul_of_nonneg_left (h a j).2 (by linarith : 0 ≤ G / 2)
    show G / 2 * _ ≤ G
    linarith

/-- On average a person gets `G/2` from this offer.

* `P`: the persons (implicit)
* `G`: the greatest gain
* `s`: the step of each person
* `j`: the person

The result is the equation. -/
theorem sway_mean (G : ℝ) (s : P → ℝ) (j : P) : (sway G s).mean j = G / 2 := by
  simp only [Offer.mean, sway, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- **What a person lacks**: what was due to them less what they have got, in units of `G/2`.

* `P`: the persons (implicit)
* `G`: the greatest gain
* `w`: how the robot chooses: its action for each list of offers, the newest one first
* `l`: the offers so far
* `j`: the person

The result is a number, negative if the person has got more than was due. -/
noncomputable def lacks (G : ℝ) (w : List (Offer Bool P) → Bool) (l : List (Offer Bool P))
    (j : P) : ℝ := (due l j - got w l j) / (G / 2)

/-- After this offer a person lacks their step more if the robot takes the action `true`, and their
step less if it takes the other one.

* `P`: the persons (implicit)
* `G`, `hG`: the greatest gain, positive
* `w`: how the robot chooses: its action for each list of offers, the newest one first
* `l`: the offers so far
* `s`: the step of each person
* `j`: the person

The result is the equation. -/
theorem lacks_sway {G : ℝ} (hG : 0 < G) (w : List (Offer Bool P) → Bool)
    (l : List (Offer Bool P)) (s : P → ℝ) (j : P) : lacks G w (sway G s :: l) j =
      lacks G w l j + (if w (sway G s :: l) then 1 else -1) * s j := by
  have h : (sway G s).gain (w (sway G s :: l)) j =
      G / 2 * (1 - (if w (sway G s :: l) then 1 else -1) * s j) := rfl
  rw [lacks, lacks, due, got, sway_mean, h]
  field_simp
  ring

/-- **One choice**: there is an offer after which the sum of the means over all persons has fallen
by at most 1, whatever the robot does.

* `P`: the persons (implicit)
* `[Fintype P]`: there are finitely many persons
* `[Nonempty P]`: there is a person
* `G`, `hG`: the greatest gain, positive
* `f`, `hf`: a function with the three properties
* `w`: how the robot chooses: its action for each list of offers, the newest one first
* `m`: the number of choices left after this one
* `l`: the offers so far

The result: the offer `o`. -/
theorem debt_next [Fintype P] [Nonempty P] {G : ℝ} (hG : 0 < G) {f : ℝ → ℝ} (hf : Gentle f)
    (w : List (Offer Bool P) → Bool) (m : ℕ) (l : List (Offer Bool P)) :
    ∃ o : Offer Bool P, o.Within G ∧
      ∑ j, spread f (m + 1) (lacks G w l j) - 1 ≤ ∑ j, spread f m (lacks G w (o :: l) j) := by
  have hg := spread_gentle hf m
  obtain ⟨s, h1, h2, h3⟩ := even_steps hg (lacks G w l)
  refine ⟨sway G s, sway_within hG.le h1, ?_⟩
  have h4 : ∑ j, spread f m (lacks G w (sway G s :: l) j) =
      ∑ j, spread f m (lacks G w l j + s j) := by
    cases h : w (sway G s :: l)
    · rw [h3]
      refine sum_congr rfl fun j _ => ?_
      rw [lacks_sway hG, h, ite_eq_right Bool.false_ne_true, neg_one_mul, ← sub_eq_add_neg]
    · refine sum_congr rfl fun j _ => ?_
      rw [lacks_sway hG, h, ite_eq_left rfl, one_mul]
  have h5 : ∑ j, (spread f (m + 1) (lacks G w l j) - (1 - s j ^ 2)) ≤
      ∑ j, (spread f m (lacks G w l j + s j) + spread f m (lacks G w l j - s j)) / 2 :=
    sum_le_sum fun j _ => by
      have := hg.bend (lacks G w l j) (s j) (h1 j)
      show (_ + _) / 2 - _ ≤ _
      linarith
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib, ← h3] at h5
  rw [h4]
  linarith

/-- **A play of `m` choices** in which the sum of the means over all persons falls by at most `m`.

* `P`: the persons (implicit)
* `[Fintype P]`: there are finitely many persons
* `[Nonempty P]`: there is a person
* `G`, `hG`: the greatest gain, positive
* `f`, `hf`: a function with the three properties
* `w`: how the robot chooses: its action for each list of offers, the newest one first
* `m`: the number of choices left
* `l`: the offers so far

The result: if all offers so far are lots over gains between 0 and `G`, there are `m` more of this
kind. -/
theorem debt_play [Fintype P] [Nonempty P] {G : ℝ} (hG : 0 < G) {f : ℝ → ℝ} (hf : Gentle f)
    (w : List (Offer Bool P) → Bool) : ∀ (m : ℕ) (l : List (Offer Bool P)),
      (∀ o ∈ l, o.Within G) → ∃ l' : List (Offer Bool P), (∀ o ∈ l', o.Within G) ∧
        l'.length = l.length + m ∧
          ∑ j, spread f m (lacks G w l j) - m ≤ ∑ j, f (lacks G w l' j)
  | 0, l, hl => ⟨l, hl, rfl, by simp [spread]⟩
  | m + 1, l, hl => by
    obtain ⟨o, h1, h2⟩ := debt_next hG hf w m l
    obtain ⟨l', h3, h4, h5⟩ := debt_play hG hf w m (o :: l) fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact hl x hx
    refine ⟨l', h3, by rw [h4, List.length_cons]; ring, ?_⟩
    push_cast
    linarith

/-- **A lower bound for the mean after some steps**: if a function is nowhere below a hump, its mean
after `m` steps is nowhere below another hump. The hump is a parabola that is open downwards, times
an exponential. The mean is compared with the one of a random walk that has the drift `tanh lam`.

* `f`, `h0`: a function that is nowhere below the first hump
* `k`: a factor of the hump (implicit)
* `lam`: the exponent (implicit)
* `c`: the centre of the parabola (implicit)
* `r`: the distance from the centre to the places where the parabola is 0 (implicit)
* `m`: the number of steps
* `x`: the place at the beginning

The result is the inequality. -/
theorem spread_low {f : ℝ → ℝ} {k lam c r : ℝ}
    (h0 : ∀ x, k * Real.exp (lam * x) * (1 - (x - c) ^ 2 / r ^ 2) ≤ f x) : ∀ (m : ℕ) (x : ℝ),
      k * Real.cosh lam ^ m * Real.exp (lam * x) *
        (1 - ((x + m * Real.tanh lam - c) ^ 2 + m * (1 - Real.tanh lam ^ 2)) / r ^ 2) ≤
          spread f m x
  | 0, x => by simpa [spread] using h0 x
  | m + 1, x => by
    have h1 := spread_low h0 m (x + 1)
    have h2 := spread_low h0 m (x - 1)
    have hc := Real.cosh_pos lam
    obtain ⟨t, ht⟩ : ∃ t, t = Real.tanh lam := ⟨_, rfl⟩
    have hs : Real.sinh lam = Real.cosh lam * t := by
      rw [ht, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ hc.ne']
    have e1 : Real.exp (lam * (x + 1)) = Real.exp (lam * x) * (Real.cosh lam * (1 + t)) := by
      rw [mul_add, Real.exp_add, mul_one, ← Real.cosh_add_sinh lam, hs]
      ring
    have e2 : Real.exp (lam * (x - 1)) = Real.exp (lam * x) * (Real.cosh lam * (1 - t)) := by
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_one, ← Real.cosh_sub_sinh lam, hs]
      ring
    rw [e1, ← ht] at h1
    rw [e2, ← ht] at h2
    rw [← ht]
    show _ ≤ (spread f m (x + 1) + spread f m (x - 1)) / 2
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (add_le_add h1 h2) two_pos.le)
    push_cast
    ring

/-- A lower bound for `cosh`. It is Hoeffding's lemma for a number with two values.

* `lam`: the number

The result is the inequality. -/
theorem cosh_low (lam : ℝ) : Real.exp (lam * Real.tanh lam - lam ^ 2 / 2) ≤ Real.cosh lam := by
  have hc := Real.cosh_pos lam
  have h2 := Real.exp_pos lam
  have h3 := Real.exp_pos (-lam)
  have hp : IsLaw fun a : Bool => (if a then Real.exp lam else Real.exp (-lam)) /
      (2 * Real.cosh lam) := by
    refine ⟨fun a => ?_, ?_⟩
    · cases a <;> simp <;> positivity
    · rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← add_div, Real.cosh_eq]
      field_simp
  have h := exp_mean_le_eighth hp (X := fun a : Bool => if a then (1 : ℝ) else -1) (G := 2)
    (fun a b => by cases a <;> cases b <;> norm_num) lam
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  have ht : Real.exp lam / (2 * Real.cosh lam) * 1 + Real.exp (-lam) / (2 * Real.cosh lam) * -1 =
      Real.tanh lam := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    field_simp
    ring
  rw [ht] at h
  have h1 : Real.exp lam / (2 * Real.cosh lam) * Real.exp (lam * (Real.tanh lam - 1)) +
      Real.exp (-lam) / (2 * Real.cosh lam) * Real.exp (lam * (Real.tanh lam - -1)) =
        Real.exp (lam * Real.tanh lam) / Real.cosh lam := by
    rw [show lam * (Real.tanh lam - 1) = lam * Real.tanh lam + -lam by ring,
      show lam * (Real.tanh lam - -1) = lam * Real.tanh lam + lam by ring, Real.exp_add,
      Real.exp_add]
    have : Real.exp lam * Real.exp (-lam) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linear_combination 2 * this
  rw [h1, div_le_iff₀ hc] at h
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
  calc Real.exp (lam * Real.tanh lam) ≤ _ := h
    _ = Real.cosh lam * Real.exp (lam ^ 2 / 2) := by rw [mul_comm]; congr 2; ring

/-- A lower bound for `tanh`.

* `lam`, `h`: the number, not negative

The result is the inequality. -/
theorem tanh_low {lam : ℝ} (h : 0 ≤ lam) : lam - lam ^ 3 ≤ Real.tanh lam := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * lam)
  have hc := Real.cosh_pos lam
  have h2 := Real.exp_pos (-lam)
  have h3 : Real.exp (2 * lam) * Real.exp (-lam) = Real.exp lam := by
    rw [← Real.exp_add]
    ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ hc, Real.sinh_eq, Real.cosh_eq]
  have h4 : (1 + 2 * lam + 2 * lam ^ 2) * Real.exp (-lam) ≤ Real.exp lam := by
    rw [← h3]
    exact mul_le_mul_of_nonneg_right (by nlinarith) h2.le
  rcases le_total 1 (lam - lam ^ 3) with h5 | h5
  · exfalso
    nlinarith [sq_nonneg (lam - 1), pow_nonneg h 3]
  · nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h4),
      mul_nonneg (pow_nonneg h 5) h2.le, mul_nonneg (pow_nonneg h 4) h2.le,
      mul_nonneg (pow_nonneg h 3) h2.le]

/-- The squared excess is nowhere below such a hump.

* `lam`, `hl`: the exponent, not negative
* `c`: the centre of the hump (implicit)
* `q`, `hq`: a positive length: the bound is `c - 3 q`, and the hump is positive between `c - 2 q`
  and `c + 2 q`
* `x`: the place

The result is the inequality. -/
theorem excess_low {lam c q : ℝ} (hl : 0 ≤ lam) (hq : 0 < q) (x : ℝ) :
    q ^ 2 * Real.exp (-(lam * (c + 2 * q))) * Real.exp (lam * x) *
      (1 - (x - c) ^ 2 / (2 * q) ^ 2) ≤ excess (c - 3 * q) x := by
  have h2 := Real.exp_pos (-(lam * (c + 2 * q)))
  have h3 := Real.exp_pos (lam * x)
  have h4 : 0 < q ^ 2 := pow_pos hq 2
  rcases le_total ((x - c) ^ 2) ((2 * q) ^ 2) with h | h
  · obtain ⟨h5, h6⟩ := abs_le_of_sq_le_sq' h (by linarith)
    have h7 : (1 - (x - c) ^ 2 / (2 * q) ^ 2) ≤ 1 := by
      have : 0 ≤ (x - c) ^ 2 / (2 * q) ^ 2 := by positivity
      linarith
    have h8 : Real.exp (-(lam * (c + 2 * q))) * Real.exp (lam * x) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      have := mul_le_mul_of_nonneg_left (by linarith : x ≤ c + 2 * q) hl
      linarith
    have h9 : q ^ 2 ≤ excess (c - 3 * q) x := by
      refine pow_le_pow_left₀ hq.le (le_trans ?_ (le_max_right _ _)) 2
      linarith
    refine le_trans ?_ h9
    calc q ^ 2 * Real.exp (-(lam * (c + 2 * q))) * Real.exp (lam * x) *
          (1 - (x - c) ^ 2 / (2 * q) ^ 2) ≤
          q ^ 2 * Real.exp (-(lam * (c + 2 * q))) * Real.exp (lam * x) * 1 :=
          mul_le_mul_of_nonneg_left h7 (mul_pos (mul_pos h4 h2) h3).le
      _ = q ^ 2 * (Real.exp (-(lam * (c + 2 * q))) * Real.exp (lam * x)) := by ring
      _ ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left h8 h4.le
      _ = q ^ 2 := mul_one _
  · refine le_trans ?_ (sq_nonneg (max 0 (x - (c - 3 * q))))
    refine mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos h4 h2) h3).le ?_
    have : 1 ≤ (x - c) ^ 2 / (2 * q) ^ 2 := (one_le_div (by positivity)).2 h
    linarith

/-- **The mean of the squared excess after `n` steps from 0**, for a bound near `(a − 3) √n`.

* `n`: the number of steps (implicit)
* `q`, `hq`, `hn`: the square root of `n`, positive
* `a`, `ha`: how far out the bound is, not negative

The result is a lower bound for this mean. -/
theorem spread_excess {n : ℕ} {q a : ℝ} (hq : 0 < q) (hn : q ^ 2 = n) (ha : 0 ≤ a) :
    3 / 4 * n * Real.exp (-(a ^ 2 / 2 + 2 * a)) ≤
      spread (excess (n * Real.tanh (a / q) - 3 * q)) n 0 := by
  obtain ⟨lam, hl⟩ : ∃ lam, lam = a / q := ⟨_, rfl⟩
  have hl0 : 0 ≤ lam := hl ▸ div_nonneg ha hq.le
  have hlq : lam * q = a := by rw [hl, div_mul_cancel₀ _ hq.ne']
  rw [← hl]
  have h := spread_low (r := 2 * q) (excess_low (c := n * Real.tanh lam) hl0 hq) n 0
  refine le_trans ?_ h
  have hc := Real.cosh_pos lam
  have h1 : Real.exp (lam * Real.tanh lam - lam ^ 2 / 2) ^ n ≤ Real.cosh lam ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le (cosh_low lam) n
  rw [← Real.exp_nat_mul] at h1
  have h2 : (3 : ℝ) / 4 ≤ 1 - ((0 + n * Real.tanh lam - n * Real.tanh lam) ^ 2 +
      n * (1 - Real.tanh lam ^ 2)) / (2 * q) ^ 2 := by
    have h3 : ((0 + n * Real.tanh lam - n * Real.tanh lam) ^ 2 +
      n * (1 - Real.tanh lam ^ 2)) / (2 * q) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity), ← hn]
      nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg (Real.tanh lam))]
    linarith
  have h4 := Real.exp_pos (-(lam * (n * Real.tanh lam + 2 * q)))
  have h5 : Real.exp (-(a ^ 2 / 2 + 2 * a)) ≤
      Real.exp (-(lam * (n * Real.tanh lam + 2 * q))) * Real.cosh lam ^ n := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 h4.le)
    rw [← Real.exp_add]
    congr 1
    rw [← hn, ← hlq]
    ring
  rw [mul_zero, Real.exp_zero, mul_one, hn]
  have h6 : (0 : ℝ) < n := hn ▸ pow_pos hq 2
  calc 3 / 4 * n * Real.exp (-(a ^ 2 / 2 + 2 * a)) =
        n * Real.exp (-(a ^ 2 / 2 + 2 * a)) * (3 / 4) := by ring
    _ ≤ n * (Real.exp (-(lam * (n * Real.tanh lam + 2 * q))) * Real.cosh lam ^ n) * _ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 h6.le) h2 (by norm_num)
          (mul_pos h6 (mul_pos h4 (pow_pos hc n))).le
    _ = _ := by ring

/-- **A lower bound for the loss without a lot**, with a number `a` that fits the number of persons.

* `P`: the persons (implicit)
* `[Fintype P]`: there are finitely many persons
* `a`, `ha`: how far some person falls behind, in units of `G/2 · √n`; not negative
* `hN`: there are at least `exp ((a + 2)² / 2)` persons
* `G`, `hG`: the greatest gain, positive
* `w`: how the robot chooses: its action for each list of offers, the newest one first
* `n`, `hn`: the number of choices, positive

The result: `n` offers after which some person has lost at least `G/2 · √n (a − 3 − a³/n)`. -/
theorem loss_sharp [Fintype P] {a : ℝ} (ha : 0 ≤ a)
    (hN : (a + 2) ^ 2 / 2 ≤ Real.log (Fintype.card P)) {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool P) → Bool) {n : ℕ} (hn : 0 < n) :
    ∃ l : List (Offer Bool P), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - G / 2 * √n * (a - 3 - a ^ 3 / n) := by
  have hN0 : 0 < Real.log (Fintype.card P) := lt_of_lt_of_le (by positivity) hN
  have hP : 0 < Fintype.card P := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.cast_zero, Real.log_zero] at hN0
    exact lt_irrefl _ hN0
  have : Nonempty P := Fintype.card_pos_iff.1 hP
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨q, eq⟩ : ∃ q, q = √(n : ℝ) := ⟨_, rfl⟩
  have hq : 0 < q := eq ▸ Real.sqrt_pos.2 n0
  have hqn : q ^ 2 = n := eq ▸ Real.sq_sqrt n0.le
  obtain ⟨b, hb⟩ : ∃ b, b = n * Real.tanh (a / q) - 3 * q := ⟨_, rfl⟩
  have h1 := spread_excess hq hqn ha
  rw [← hb] at h1
  obtain ⟨l, h2, h3, h4⟩ := debt_play hG (excess_gentle b) w n [] (by simp)
  have h5 : ∀ j, lacks G w [] j = 0 := fun j => by simp [lacks, due, got]
  simp only [h5, sum_const, card_univ, nsmul_eq_mul] at h4
  have h6 : 1 < Fintype.card P * (3 / 4 * Real.exp (-(a ^ 2 / 2 + 2 * a))) := by
    have h7 : Real.exp ((a + 2) ^ 2 / 2) ≤ Fintype.card P := by
      rw [← Real.exp_log (Nat.cast_pos.2 hP : (0 : ℝ) < Fintype.card P)]
      exact Real.exp_le_exp.2 hN
    have h8 : Real.exp ((a + 2) ^ 2 / 2) * Real.exp (-(a ^ 2 / 2 + 2 * a)) = Real.exp 2 := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h9 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-(a ^ 2 / 2 + 2 * a))).le
    rw [h8] at h9
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have h7 : 0 < ∑ j, excess b (lacks G w l j) := by
    have h8 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card P))
    have h9 := mul_lt_mul_of_pos_left h6 n0
    nlinarith
  obtain ⟨j, -, hj⟩ := exists_lt_of_sum_lt (by simpa using h7 :
    ∑ _j : P, (0 : ℝ) < ∑ j, excess b (lacks G w l j))
  refine ⟨l, h2, by rw [h3]; simp, j, ?_⟩
  have h8 : b < lacks G w l j := by
    by_contra h9
    unfold excess at hj
    rw [max_eq_left (by linarith [not_lt.1 h9])] at hj
    norm_num at hj
  have h9 : q * (a - 3 - a ^ 3 / n) ≤ b := by
    have t := mul_le_mul_of_nonneg_left (tanh_low (div_nonneg ha hq.le)) n0.le
    have e : (n : ℝ) * (a / q - (a / q) ^ 3) = q * (a - a ^ 3 / n) := by
      rw [← hqn]
      field_simp
    rw [e] at t
    rw [hb]
    linarith
  have h10 := h9.trans h8.le
  unfold lacks at h10
  rw [le_div_iff₀ (by linarith)] at h10
  rw [← eq]
  linarith

/-- **With `N` persons the greatest loss without a lot is at least `G √(n ln N / 2) (1 − 5/√(2 ln N)
− 2 ln N / n)`.**

* `P`: the persons (implicit)
* `[Fintype P]`: there are finitely many persons
* `hN`: there are at least 8 persons, so that `ln N` is at least 2
* `G`, `hG`: the greatest gain, positive
* `w`: how the robot chooses: its action for each list of offers, the newest one first
* `n`, `hn`: the number of choices, positive

The result: `n` offers after which some person has lost at least this much. -/
theorem loss_log [Fintype P] (hN : 2 ≤ Real.log (Fintype.card P)) {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool P) → Bool) {n : ℕ} (hn : 0 < n) :
    ∃ l : List (Offer Bool P), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - G * √(n * Real.log (Fintype.card P) / 2) *
        (1 - 5 / √(2 * Real.log (Fintype.card P)) - 2 * Real.log (Fintype.card P) / n) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log (Fintype.card P) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = √(2 * u) := ⟨_, rfl⟩
  rw [← hu] at hN ⊢
  rw [← hL]
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL2 : L ^ 2 = 2 * u := hL ▸ Real.sq_sqrt (by linarith)
  have hL1 : 2 ≤ L := hL ▸ Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨l, h1, h2, j, h3⟩ := loss_sharp (a := L - 2) (by linarith)
    (by rw [sub_add_cancel, hL2, ← hu]; linarith) hG w hn
  refine ⟨l, h1, h2, j, h3.trans ?_⟩
  have e : √(n * u / 2) = √n * L / 2 := by
    rw [hL, ← Real.sqrt_mul n0.le, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ n * (2 * u) by positivity)
    linarith
  have h4 : (L - 2) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h5 : (L - 2) ^ 3 / n ≤ L ^ 3 / n := div_le_div_of_nonneg_right h4 n0.le
  have h6 : L * (1 - 5 / L - 2 * u / n) = L - 5 - L ^ 3 / n := by
    rw [← hL2]
    field_simp
  have h7 : 0 ≤ G / 2 * √(n : ℝ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h8 := mul_le_mul_of_nonneg_left (by linarith :
    L - 5 - L ^ 3 / n ≤ L - 2 - 3 - (L - 2) ^ 3 / n) h7
  rw [← h6] at h8
  rw [e]
  linarith

/-- **The least loss is `G √(n ln N / 2)` up to a factor that goes to 1.** The upper bound is
`ledger_loss` in `Ledger.lean`; this is the lower one.

* `δ`, `hδ`: how much the factor may differ from 1, positive

The result: a number `N₀` of persons and a number `k` with the following property. With at least
`N₀` persons and at least `k ln N` choices there is, for each way to choose without a lot, a play in
which some person loses at least `1 − δ` times this amount. -/
theorem loss_limit {δ : ℝ} (hδ : 0 < δ) : ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ k : ℝ, 0 < k ∧
    ∀ (P : Type) [Fintype P], N₀ ≤ Fintype.card P → ∀ {G : ℝ}, 0 < G →
      ∀ (w : List (Offer Bool P) → Bool) {n : ℕ}, k * Real.log (Fintype.card P) ≤ n →
        ∃ l : List (Offer Bool P), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
          ∃ j, got w l j ≤ due l j - (1 - δ) * (G * √(n * Real.log (Fintype.card P) / 2)) := by
  refine ⟨⌈Real.exp (50 / δ ^ 2 + 2)⌉₊ + 2, by omega, 4 / δ, by positivity,
    fun P _ hP G hG w n hn => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log (Fintype.card P) := ⟨_, rfl⟩
  have h0 : (0 : ℝ) < 50 / δ ^ 2 := by positivity
  have h1 : 50 / δ ^ 2 + 2 ≤ u := by
    have h2 : Real.exp (50 / δ ^ 2 + 2) ≤ Fintype.card P := by
      refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
      omega
    rw [hu, ← Real.log_exp (50 / δ ^ 2 + 2)]
    exact Real.log_le_log (Real.exp_pos _) h2
  rw [← hu] at hn ⊢
  have u0 : 0 < u := by linarith
  have n0 : (0 : ℝ) < n := (mul_pos (by positivity) u0).trans_le hn
  obtain ⟨l, h2, h3, j, h4⟩ := loss_log (P := P) (by rw [← hu]; linarith) hG w (Nat.cast_pos.1 n0)
  rw [← hu] at h4
  refine ⟨l, h2, h3, j, h4.trans ?_⟩
  have h5 : 10 / δ ≤ √(2 * u) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (10 / δ) ^ 2 = 2 * (50 / δ ^ 2) := by ring
    linarith
  have h6 : 5 / √(2 * u) ≤ δ / 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h5)]
    rw [div_le_iff₀ hδ] at h5
    linarith
  have h7 : 2 * u / n ≤ δ / 2 := by
    rw [div_le_iff₀ n0]
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hn
    linarith
  have h8 := mul_le_mul_of_nonneg_left (by linarith :
    1 - δ ≤ 1 - 5 / √(2 * u) - 2 * u / n) (mul_nonneg hG.le (Real.sqrt_nonneg (n * u / 2)))
  linarith

/-- **The factor `√(1/2)` is the least one.** Consider bounds of the form `c G √(n ln N)` for the
loss of every person, for all numbers `N ≥ 2` of persons and all numbers `n ≥ 1` of choices.

* `c`: the factor (implicit)

The result: the robot can keep such a bound, by a way to choose that may depend on `N`, `G` and `n`,
if and only if `c` is at least `√(1/2)`. -/
theorem least_factor {c : ℝ} : (∀ N : ℕ, 2 ≤ N → ∀ G : ℝ, 0 < G → ∀ n : ℕ, 0 < n →
    ∃ w : List (Offer Bool (Fin N)) → Bool, ∀ l, (∀ o ∈ l, o.Within G) → l.length ≤ n →
      ∀ j, due l j - c * (G * √(n * Real.log N)) ≤ got w l j) ↔ √(1 / 2) ≤ c := by
  have e : ∀ x : ℝ, √(x / 2) = √(1 / 2) * √x := fun x => by
    rw [← Real.sqrt_mul (by norm_num), div_eq_mul_one_div x 2, mul_comm]
  have s0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro h
    by_contra hc
    have hc := not_le.1 hc
    obtain ⟨N, h1, k, hk, h2⟩ := loss_limit (δ := (1 - c / √(1 / 2)) / 2)
      (half_pos (sub_pos.2 ((div_lt_one s0).2 hc)))
    have hN : 0 < Real.log N := Real.log_pos (by exact_mod_cast h1)
    obtain ⟨n, hn⟩ := exists_nat_ge (k * Real.log N)
    have n0 : (0 : ℝ) < n := (mul_pos hk hN).trans_le hn
    obtain ⟨w, hw⟩ := h N h1 1 one_pos n (Nat.cast_pos.1 n0)
    obtain ⟨l, h3, h4, j, h5⟩ := h2 (Fin N) (by simp) one_pos w (n := n) (by simpa using hn)
    have h6 := hw l h3 h4.le j
    rw [Fintype.card_fin, e (n * Real.log N)] at h5
    have h7 : 0 < √(n * Real.log N) := Real.sqrt_pos.2 (mul_pos n0 hN)
    have h8 : (1 - (1 - c / √(1 / 2)) / 2) * √(1 / 2) = (√(1 / 2) + c) / 2 := by
      field_simp
      ring
    have h9 : (√(1 / 2) + c) / 2 * √(n * Real.log N) ≤ c * √(n * Real.log N) := by
      rw [← h8]
      linarith
    have := le_of_mul_le_mul_right h9 h7
    linarith
  · intro hc N hN G hG n hn
    have : NeZero N := ⟨by omega⟩
    obtain ⟨w, hw⟩ := ledger_loss (A := Bool) (P := Fin N) hG (by simpa using hN) hn
    refine ⟨w, fun l h1 h2 j => le_trans ?_ (hw l h1 h2 j)⟩
    rw [Fintype.card_fin, e]
    have := mul_le_mul_of_nonneg_right hc
      (mul_nonneg hG.le (Real.sqrt_nonneg (n * Real.log N)))
    linarith

end Ledger
end SafeAgents
