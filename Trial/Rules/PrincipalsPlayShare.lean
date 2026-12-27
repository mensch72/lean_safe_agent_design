import Trial.Rules.PrincipalsPlayGain

/-!
# Shares of a whole play, and ways to help that only look ahead

A way to help (`Course.Helps`) gives for all reports, each play and each number of the ends the mean
of this number at the end. It *only looks ahead* (`Course.LooksAhead`) if what the robot does in the
rest of a play is what it would do if the rest were the whole play; so it does not depend on what
has been done before. This is how behaviour is usually computed, backwards from the ends. A new lot
in every choice and one sum only look ahead (`lotEach_ahead`, `oneSum_ahead`).

**Shares.** One lot before the play gives each person the share of the weight in the whole play
(`Course.ShareOfPlay`, `lotOnce_share`). `ahead_no_share`: no way to help that only looks ahead does
this for all reports and plays, whatever the strengths are, as soon as two persons have a positive
weight. So one lot before the play does not only look ahead (`lotOnce_not_ahead`): it remembers whom
it helps.

The play of the proof (`Course.goOn`): the robot lets the play go on or stops it; if it goes on, the
robot chooses for whom of the persons it does something. Person `j` would like it most that the play
stops, the others want that it goes on. The shares of the second choice, taken as a play of its own,
say how often each person is followed there. Then the others get their shares of the whole play only
if it almost never stops, and `j` only if it often does.

**A small weight with a large say.** With a new lot in every choice a report can change more than
the weight. `each_threat`: two persons, the first with the weight `w`. The first one wants the play
to stop, the second one that it goes on, because the robot will then most likely choose what the
second one likes. If the first one reports to like, in the second choice, the action that the second
one does not want, then going on is worth less for the second one than stopping, and now the lots of
both persons stop the play. For small `ε` and great strengths the first person gets at least `1 − ε`
instead of at most `w + ε`, where 1 is the best. Hence for `w < 1/2` and any strengths a person's
report can change the probability of an event by more than the weight (`each_not_smallSay`); with
one lot before the play it cannot (`lotOnce_smallSay`).

Definitions: `Course.Helps`, `Course.LooksAhead`, `Course.ShareOfPlay`, `Course.SmallSayOnPlay`,
`Course.later`, `Course.goOn`, `Course.truth`, `Course.threat`.
-/

namespace SafeAgents.Constrained

open Finset

namespace Course

variable {Ω I : Type}

/-- the type of the ways to help several persons: from the reports of all persons, a play and a
number for each end they compute the mean of this number at the end.

* `I`: the persons
* `Ω`: the ends of the play

The result is a type. -/
abbrev Helps (I Ω : Type) : Type := (I → Ω → ℝ) → Course Ω → (Ω → ℝ) → ℝ

/-- **the way to help only looks ahead**: what the robot does in the rest of a play does not depend
on what has been done before.

* `I`: the persons (implicit)
* `Ω`: the ends of the play (implicit)
* `P`: the way to help

The result is a proposition. -/
structure LooksAhead (P : Helps I Ω) : Prop where
  /-- if the play has ended, the mean is the number of this end -/
  done : ∀ x ω u, P x (done ω) u = u ω
  /-- in a choice the robot takes each action with a probability that does not depend on `u`, and
  after an action it does what it would do if the rest were the whole play -/
  robot : ∀ x n (next : Fin (n + 1) → Course Ω), ∃ q : Fin (n + 1) → ℝ, IsLaw q ∧
    ∀ u, P x (robot n next) u = ∑ k, q k * P x (next k) u
  /-- after an event the robot does what it would do if the rest were the whole play -/
  chance : ∀ x n p (next : Fin (n + 1) → Course Ω) u,
    P x (chance n p next) u = ∑ k, p k * P x (next k) u

/-- **each person gets the share of the weight in the whole play**: of what the person would get if
the robot helped nobody else, counted from a lower bound `m` of the person's values.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of each person
* `w`: the weight of each person
* `P`: the way to help

The result is a proposition. -/
def ShareOfPlay (α w : I → ℝ) (P : Helps I Ω) : Prop :=
  ∀ (x : I → Ω → ℝ) (T : Course Ω), T.Ok → ∀ (i : I) (m : ℝ), (∀ ω, m ≤ x i ω) →
    w i * (alone (α i) (x i) T (x i) - m) ≤ P x T (x i) - m

/-- **no report has a say greater than the weight**: whatever person `i` reports, the mean at the
end of a number between 0 and 1 changes by at most `w i`.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[DecidableEq I]`: one can decide whether two persons are the same
* `w`: the weight of each person
* `P`: the way to help

The result is a proposition. -/
def SmallSayOnPlay [DecidableEq I] (w : I → ℝ) (P : Helps I Ω) : Prop :=
  ∀ (x : I → Ω → ℝ) (T : Course Ω), T.Ok → ∀ (i : I) (y u : Ω → ℝ), (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) →
    |P (Function.update x i y) T u - P x T u| ≤ w i

/-- **one lot before the play gives each person the share of the weight.**

* `hw`: `IsLaw w`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person (implicit), with `hw`: a law

The result is the property. -/
theorem lotOnce_share [Fintype I] (α : I → ℝ) {w : I → ℝ} (hw : IsLaw w) :
    ShareOfPlay α w (lotOnce α w : Helps I Ω) :=
  fun x _ hT i _ hx => once_share α hw x i hT hx

/-- **with one lot before the play no report has a say greater than the weight.**

* `hw`: `IsLaw w`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: one can decide whether two persons are the same
* `α`: the strength of each person
* `w`: the weight of each person (implicit), with `hw`: a law

The result is the property. -/
theorem lotOnce_smallSay [Fintype I] [DecidableEq I] (α : I → ℝ) {w : I → ℝ} (hw : IsLaw w) :
    SmallSayOnPlay w (lotOnce α w : Helps I Ω) :=
  fun x _ hT i y _ hu => once_say α hw.1 x i y hT hu

/-- a new lot in every choice only looks ahead.

* `hw`: `IsLaw w`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person (implicit), with `hw`: a law

The result is the property. -/
theorem lotEach_ahead [Fintype I] (α : I → ℝ) {w : I → ℝ} (hw : IsLaw w) :
    LooksAhead (lotEach α w : Helps I Ω) where
  done _ _ _ := rfl
  robot x n next := by
    refine ⟨fun k => ∑ i, w i * soft (α i) (fun j => lotEach α w x (next j) (x i)) k, ⟨fun k =>
      sum_nonneg fun i _ => mul_nonneg (hw.1 i) (soft_pos _ _ _).le, ?_⟩, fun u => rfl⟩
    rw [sum_comm]
    calc _ = ∑ i, w i := sum_congr rfl fun i _ => by rw [← mul_sum, (soft_law _ _).2, mul_one]
      _ = 1 := hw.2
  chance _ _ _ _ _ := rfl

/-- following one sum only looks ahead.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person

The result is the property. -/
theorem oneSum_ahead [Fintype I] (α : I → ℝ) : LooksAhead (oneSum α : Helps I Ω) where
  done _ _ _ := rfl
  robot _ _ _ := ⟨_, soft_law _ _, fun _ => rfl⟩
  chance _ _ _ _ _ := rfl

/-- the most that the robot can do is at least what it can do after any action.

* `Ω`: the ends of the play (implicit)
* `u`: a number for each end
* `n`: one less than the number of actions (implicit)
* `next`: the play after each action
* `k`: an action

The result is the inequality. -/
theorem best_ge (u : Ω → ℝ) {n : ℕ} (next : Fin (n + 1) → Course Ω) (k : Fin (n + 1)) :
    best u (next k) ≤ best u (robot n next) := by
  rw [best]
  exact le_sup' (fun k => best u (next k)) (mem_univ k)

/-- the second choice of the example: the robot chooses one of `n + 1` persons, and the play ends.

* `n`: one less than the number of persons

The result is a play; its ends are the persons, and one more end, `none`, that it does not reach. -/
def later (n : ℕ) : Course (Option (Fin (n + 1))) := robot n fun k => done (some k)

/-- **the play of the example**: the robot lets the play go on to the choice `later` (action 0) or
stops it with the end `none` (action 1).

* `n`: one less than the number of persons

The result is a play. -/
def goOn (n : ℕ) : Course (Option (Fin (n + 1))) :=
  robot 1 fun k => if k = 0 then later n else done none

/-- **no way to help that only looks ahead gives each person the share of the weight in every
play**, whatever the strengths are, if two persons have a positive weight.

* `hα`, `hw`, `hij`, `hi`, `hj`, `hP`: `∀ (i : Fin (n + 1)), 0 < α i`; `IsLaw w`; `i ≠ j`; `0 < w
  i`; `0 < w j`; `LooksAhead P`
* `n`: one less than the number of persons (implicit)
* `α`: the strength of each person (implicit), with `hα`: positive
* `w`: the weight of each person (implicit), with `hw`: a law
* `i`: a person (implicit), with `hi`: with a positive weight
* `j`: another person (implicit), with `hij`: not `i`, and `hj`: with a positive weight
* `P`: the way to help (implicit), with `hP`: it only looks ahead

The result: `ShareOfPlay` fails. -/
theorem ahead_no_share {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i) {w : Fin (n + 1) → ℝ}
    (hw : IsLaw w) {i j : Fin (n + 1)} (hij : i ≠ j) (hi : 0 < w i) (hj : 0 < w j)
    {P : Helps (Fin (n + 1)) (Option (Fin (n + 1)))} (hP : LooksAhead P) :
    ¬ ShareOfPlay α w P := by
  classical
  intro hS
  have okL : (later n).Ok := fun _ => trivial
  have okT : (goOn n).Ok := by
    intro k
    show (if k = 0 then later n else done none).Ok
    split_ifs
    exacts [okL, trivial]
  have wle : ∀ l, w l ≤ 1 := fun l => by
    rw [← hw.2]
    exact single_le_sum (fun j _ => hw.1 j) (mem_univ l)
  set e := w i * w j / 20 with he
  have e0 : 0 < e := by positivity
  set A := ∑ l, (softness 0 (goOn n) + softness 0 (later n) + 1) / α l with hA
  have sT := softness_nonneg le_rfl okT
  have sL := softness_nonneg le_rfl okL
  have hAl : ∀ l, softness 0 (goOn n) / α l ≤ A ∧ softness 0 (later n) / α l ≤ A := by
    intro l
    have h1 : (softness 0 (goOn n) + softness 0 (later n) + 1) / α l ≤ A :=
      single_le_sum (f := fun l => (softness 0 (goOn n) + softness 0 (later n) + 1) / α l)
        (fun l _ => div_nonneg (by linarith) (hα l).le) (mem_univ l)
    exact ⟨(div_le_div_of_nonneg_right (by linarith) (hα l).le).trans h1,
      (div_le_div_of_nonneg_right (by linarith) (hα l).le).trans h1⟩
  have A0 : 0 < A := sum_pos (fun l _ => div_pos (by linarith) (hα l)) univ_nonempty
  set K := A / e with hK
  have K0 : 0 < K := by positivity
  have hKe : A = e * K := by
    rw [hK]
    field_simp
  let x : Fin (n + 1) → Option (Fin (n + 1)) → ℝ := fun l o =>
    match o with
    | none => if l = j then K else 0
    | some k => if k = l then (if l = j then K / 2 else K) else 0
  have x0 : ∀ l o, 0 ≤ x l o := by
    intro l o
    cases o with
    | none => simp only [x]; split_ifs <;> linarith
    | some k => simp only [x]; split_ifs <;> linarith
  obtain ⟨q, hq, hq'⟩ := hP.robot x n fun k => done (some k)
  obtain ⟨r, hr, hr'⟩ := hP.robot x 1 fun k => if k = 0 then later n else done none
  have hL : ∀ u, P x (later n) u = ∑ k, q k * u (some k) := by
    intro u
    rw [later, hq' u]
    exact sum_congr rfl fun k _ => by rw [hP.done]
  have hT : ∀ u, P x (goOn n) u = r 0 * ∑ k, q k * u (some k) + r 1 * u none := by
    intro u
    rw [goOn, hr' u, Fin.sum_univ_two]
    simp only [ite_true, Fin.isValue, one_ne_zero, ite_false, hP.done, hL]
  have hr1 : r 1 = 1 - r 0 := by
    have := hr.2
    rw [Fin.sum_univ_two] at this
    linarith
  have hxL : ∀ l, ∑ k, q k * x l (some k) = q l * (if l = j then K / 2 else K) := by
    intro l
    rw [sum_eq_single l]
    · simp [x]
    · intro k _ hk
      simp [x, hk]
    · intro h
      exact absurd (mem_univ l) h
  -- the shares in the second choice, taken alone
  have bL : ∀ l, (if l = j then K / 2 else K) ≤ best (x l) (later n) := by
    intro l
    have := best_ge (x l) (fun k => done (some k)) l
    simpa [later, best, x] using this
  have sh1 : ∀ l, w l * (1 - 2 * e) ≤ q l := by
    intro l
    have h1 := hS x (later n) okL l 0 (x0 l)
    rw [sub_zero, sub_zero, hL, hxL] at h1
    have h2 := (best_le_alone (hα l) (x l) okL)
    have h3 := (hAl l).2
    have h4 : w l * ((if l = j then K / 2 else K) - A) ≤ q l * (if l = j then K / 2 else K) :=
      (mul_le_mul_of_nonneg_left (by linarith [bL l]) (hw.1 l)).trans h1
    rw [hKe] at h4
    have wl := hw.1 l
    split_ifs at h4
    · have h5 : w l * (1 - 2 * e) * (K / 2) ≤ q l * (K / 2) := by nlinarith
      exact le_of_mul_le_mul_right h5 (by linarith)
    · have h5 : w l * (1 - 2 * e) * K ≤ q l * K := by
        have : 0 ≤ w l * e * K := by positivity
        nlinarith
      exact le_of_mul_le_mul_right h5 K0
  have up : ∀ l, q l ≤ w l + 2 * e := by
    intro l
    have h1 := hq.2
    have h2 := hw.2
    rw [← add_sum_erase univ q (mem_univ l)] at h1
    rw [← add_sum_erase univ w (mem_univ l)] at h2
    have h3 : (1 - 2 * e) * ∑ k ∈ univ.erase l, w k ≤ ∑ k ∈ univ.erase l, q k := by
      rw [mul_sum]
      exact sum_le_sum fun k _ => by rw [mul_comm]; exact sh1 k
    have h4 : ∑ k ∈ univ.erase l, w k = 1 - w l := by linarith
    rw [h4] at h3
    have := mul_nonneg e0.le (hw.1 l)
    nlinarith
  -- the shares in the whole play
  have bT : ∀ l, K ≤ best (x l) (goOn n) := by
    intro l
    by_cases hl : l = j
    · have := best_ge (x l) (fun k : Fin 2 => if k = 0 then later n else done none) 1
      simp [goOn, best, x, hl]
    · have h1 := bL l
      rw [ite_eq_right hl] at h1
      refine h1.trans ?_
      have := best_ge (x l) (fun k : Fin 2 => if k = 0 then later n else done none) 0
      simpa [goOn] using this
  have sh2 : ∀ l, w l * (K - A) ≤
      r 0 * (q l * (if l = j then K / 2 else K)) + r 1 * (if l = j then K else 0) := by
    intro l
    have h1 := hS x (goOn n) okT l 0 (x0 l)
    rw [sub_zero, sub_zero, hT, hxL] at h1
    have h2 := best_le_alone (hα l) (x l) okT
    have h3 := (hAl l).1
    exact (mul_le_mul_of_nonneg_left (by linarith [bT l]) (hw.1 l)).trans h1
  have h2 : w i * (1 - e) ≤ r 0 * q i := by
    have h := sh2 i
    rw [ite_eq_right hij, ite_eq_right hij, hKe] at h
    refine le_of_mul_le_mul_right (a := K) ?_ K0
    nlinarith
  have h3 : w j * (1 - e) ≤ r 0 * q j / 2 + (1 - r 0) := by
    have h := sh2 j
    rw [ite_eq_left rfl, ite_eq_left rfl, hKe, hr1] at h
    refine le_of_mul_le_mul_right (a := K) ?_ K0
    nlinarith
  have a0 := hr.1 0
  have a1 : r 0 ≤ 1 := by
    have := hr.1 1
    linarith
  have h4 : r 0 * q i ≤ r 0 * (w i + 2 * e) := mul_le_mul_of_nonneg_left (up i) a0
  have h5 : r 0 * q j ≤ w j + 2 * e := by
    have := mul_le_mul_of_nonneg_left (up j) a0
    have h6 : r 0 * (w j + 2 * e) ≤ 1 * (w j + 2 * e) :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    linarith
  have h6 : r 0 * e ≤ e := by nlinarith
  have wi := wle i
  have wj := wle j
  have h7 : w i * e ≤ e := by nlinarith
  have h8 : w j * e ≤ e := by nlinarith
  have h9 : (1 - r 0) * w i ≤ 3 * e := by nlinarith
  have h10 : w j / 2 - 2 * e ≤ 1 - r 0 := by nlinarith
  have h11 : w i * (w j / 2 - 2 * e) ≤ w i * (1 - r 0) := mul_le_mul_of_nonneg_left h10 hi.le
  have h12 : w i * w j = 20 * e := by rw [he]; ring
  nlinarith

/-- one lot before the play does not only look ahead, if two persons have a positive weight.

* `hα`, `hw`, `hij`, `hi`, `hj`: `∀ (i : Fin (n + 1)), 0 < α i`; `IsLaw w`; `i ≠ j`; `0 < w i`; `0 <
  w j`
* `n`: one less than the number of persons (implicit)
* `α`: the strength of each person (implicit), with `hα`: positive
* `w`: the weight of each person (implicit), with `hw`: a law
* `i`: a person (implicit), with `hi`: with a positive weight
* `j`: another person (implicit), with `hij`: not `i`, and `hj`: with a positive weight

The result: `LooksAhead` fails. -/
theorem lotOnce_not_ahead {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    {w : Fin (n + 1) → ℝ} (hw : IsLaw w) {i j : Fin (n + 1)} (hij : i ≠ j) (hi : 0 < w i)
    (hj : 0 < w j) :
    ¬ LooksAhead (lotOnce α w : Helps (Fin (n + 1)) (Option (Fin (n + 1)))) :=
  fun h => ahead_no_share hα hw hij hi hj h (lotOnce_share α hw)

/-- in a soft choice an action that is worth less than another one is unlikely.

* `α`: the strength
* `n`: one less than the number of actions (implicit)
* `q`: the value of each action
* `k`: the action
* `j`: another action

The result: the probability of `k` is at most `exp(α (q k − q j))`. -/
theorem soft_le (α : ℝ) {n : ℕ} (q : Fin (n + 1) → ℝ) (k j : Fin (n + 1)) :
    soft α q k ≤ Real.exp (α * (q k - q j)) := by
  have h1 : Real.exp (α * q j) ≤ ∑ i, Real.exp (α * q i) :=
    single_le_sum (f := fun i => Real.exp (α * q i)) (fun i _ => (Real.exp_pos _).le) (mem_univ j)
  rw [soft, mul_sub, Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) h1

/-- `exp(−t)` is at most `1/t`.

* `ht`: `0 < t`
* `t`: a number (implicit), with `ht`: positive

The result is the inequality. -/
theorem exp_neg_le {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le ht (by linarith [Real.add_one_le_exp t])

/-- a new lot in every choice, in the play of the example with two persons: the mean at the end,
written out.

* `α`: the strength of each person
* `w`: the weight of each person
* `x`: the reported values of each person
* `u`: a number for each end

The result is the equation; `c`, `d` are the probabilities of the two actions in the second choice,
and `b i` is what going on is worth for person `i`. -/
theorem each_goOn (α w : Fin 2 → ℝ) (x : Fin 2 → Option (Fin 2) → ℝ) (u : Option (Fin 2) → ℝ) :
    let c := ∑ i, w i * soft (α i) ![x i (some 0), x i (some 1)] 0
    let d := ∑ i, w i * soft (α i) ![x i (some 0), x i (some 1)] 1
    let b := fun i => c * x i (some 0) + d * x i (some 1)
    lotEach α w x (goOn 1) u =
      (∑ i, w i * soft (α i) ![b i, x i none] 0) * (c * u (some 0) + d * u (some 1)) +
        (∑ i, w i * soft (α i) ![b i, x i none] 1) * u none := by
  intro c d b
  have h1 : ∀ i, (fun j : Fin 2 => lotEach α w x (done (some j)) (x i)) =
      ![x i (some 0), x i (some 1)] := by
    intro i
    funext j
    fin_cases j <;> rfl
  have hL : ∀ u, lotEach α w x (later 1) u = c * u (some 0) + d * u (some 1) := by
    intro u
    rw [later, lotEach]
    simp only [h1, c, d]
    exact Fin.sum_univ_two _
  have h2 : ∀ i, (fun j : Fin 2 => lotEach α w x (if j = 0 then later 1 else done none) (x i)) =
      ![b i, x i none] := by
    intro i
    funext j
    fin_cases j
    · exact hL (x i)
    · rfl
  rw [goOn, lotEach]
  simp only [h2]
  refine (Fin.sum_univ_two _).trans ?_
  congr 1
  exact congrArg _ (hL u)

/-- a soft choice between two actions: the probabilities add up to 1 and are between 0 and 1.

* `α`: the strength
* `q`: the value of each action

The result: the equation and three inequalities. -/
theorem soft_two (α : ℝ) (q : Fin (1 + 1) → ℝ) :
    soft α q 1 = 1 - soft α q 0 ∧ 0 ≤ soft α q 0 ∧ soft α q 0 ≤ 1 ∧ soft α q 1 ≤ 1 := by
  have h := (soft_law α q).2
  rw [Fin.sum_univ_two] at h
  have h0 := soft_pos α q 0
  have h1 := soft_pos α q 1
  refine ⟨by linarith, h0.le, by linarith, by linarith⟩

/-- there is a strength that is great enough for the example.

* `h0`, `he`: `0 < w`; `0 < e`
* `w`: the weight of the first person (implicit), with `h0`: positive
* `e`: a number (implicit), with `he`: positive

The result: a strength for which two exponentials are small. -/
theorem threat_strength {w e : ℝ} (h0 : 0 < w) (he : 0 < e) :
    ∃ α : ℝ, 0 < α ∧ Real.exp (-(α / 2)) ≤ w * e / 8 ∧ Real.exp (-(α * w / 8)) ≤ e / 2 := by
  refine ⟨16 / (w * e), by positivity, ?_, ?_⟩
  · refine (exp_neg_le (by positivity)).trans (le_of_eq ?_)
    field_simp
    norm_num
  · refine (exp_neg_le (by positivity)).trans (le_of_eq ?_)
    field_simp
    norm_num

/-- the example with the true values: the first person gets little more than the weight.

* `h0`, `h1`, `he0`, `he1`, `hα`, `hE`, `hF`: `0 < w`; `w < 1`; `0 < e`; `e ≤ 1`; `0 < α`; `Real.exp
  (-(α / 2)) ≤ w * e / 8`; `Real.exp (-(α * w / 8)) ≤ e / 2`
* `w`: the weight of the first person (implicit), with `h0`, `h1`: between 0 and 1
* `e`: a number (implicit), with `he0`, `he1`: positive and at most 1
* `α`: the strength (implicit), with `hα`: positive, and `hE`, `hF`: great enough

The result is the inequality. -/
theorem threat_truth {w e α : ℝ} (h0 : 0 < w) (h1 : w < 1) (he0 : 0 < e) (he1 : e ≤ 1)
    (hα : 0 < α) (hE : Real.exp (-(α / 2)) ≤ w * e / 8) (hF : Real.exp (-(α * w / 8)) ≤ e / 2) :
    w * soft α ![(0 : ℝ), 1] 1 + (1 - w) * soft α
      ![w * soft α ![(0 : ℝ), 0] 0 + (1 - w) * soft α ![(1 : ℝ), 0] 0, 1 - 3 * w / 4] 1 ≤
        w + e := by
  have half : soft α ![(0 : ℝ), 0] 0 = 1 / 2 := by
    simp [soft]
    norm_num
  have hs : 1 - w * e / 8 ≤ soft α ![(1 : ℝ), 0] 0 := by
    have h := soft_le α ![(1 : ℝ), 0] 1 0
    have h2 : Real.exp (α * ((![(1 : ℝ), 0] : Fin 2 → ℝ) 1 - (![(1 : ℝ), 0] : Fin 2 → ℝ) 0)) ≤
        Real.exp (-(α / 2)) := by
      refine Real.exp_le_exp.2 ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have h3 := (soft_two α ![(1 : ℝ), 0]).1
    linarith
  rw [half]
  have hwe : w * e ≤ w := by nlinarith
  have g2 : soft α ![w * (1 / 2) + (1 - w) * soft α ![(1 : ℝ), 0] 0, 1 - 3 * w / 4] 1 ≤
      e / 2 := by
    refine (soft_le α _ 1 0).trans (le_trans (Real.exp_le_exp.2 ?_) hF)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have g3 : (1 - w) * (1 - w * e / 8) ≤ (1 - w) * soft α ![(1 : ℝ), 0] 0 :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    have g5 : (1 - w) * (w * e / 8) ≤ w / 8 := by nlinarith [mul_pos h0 he0]
    have g4 : 1 - 3 * w / 4 - (w * (1 / 2) + (1 - w) * soft α ![(1 : ℝ), 0] 0) ≤ -(w / 8) := by
      linarith
    calc α * _ ≤ α * -(w / 8) := mul_le_mul_of_nonneg_left g4 hα.le
      _ = _ := by ring
  have g5 : w * soft α ![(0 : ℝ), 1] 1 ≤ w * 1 :=
    mul_le_mul_of_nonneg_left (soft_two α ![(0 : ℝ), 1]).2.2.2 h0.le
  have g6 := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ 1 - w)
  have g7 : (1 - w) * (e / 2) ≤ e := by nlinarith [mul_pos h0 he0]
  linarith

/-- the example with the other report: the first person gets almost 1.

* `h0`, `h1`, `he0`, `he1`, `hα`, `hE`, `hF`: `0 < w`; `w < 1`; `0 < e`; `e ≤ 1`; `0 < α`; `Real.exp
  (-(α / 2)) ≤ w * e / 8`; `Real.exp (-(α * w / 8)) ≤ e / 2`
* `w`: the weight of the first person (implicit), with `h0`, `h1`: between 0 and 1
* `e`: a number (implicit), with `he0`, `he1`: positive and at most 1
* `α`: the strength (implicit), with `hα`: positive, and `hE`, `hF`: great enough

The result is the inequality. -/
theorem threat_lie {w e α : ℝ} (h0 : 0 < w) (h1 : w < 1) (he0 : 0 < e) (he1 : e ≤ 1)
    (hα : 0 < α) (hE : Real.exp (-(α / 2)) ≤ w * e / 8) (hF : Real.exp (-(α * w / 8)) ≤ e / 2) :
    1 ≤ w * soft α
        ![(w * soft α ![(0 : ℝ), 2⁻¹] 1 + (1 - w) * soft α ![(1 : ℝ), 0] 1) * 2⁻¹, 1] 1 +
      (1 - w) * soft α
        ![w * soft α ![(0 : ℝ), 2⁻¹] 0 + (1 - w) * soft α ![(1 : ℝ), 0] 0, 1 - 3 * w / 4] 1 +
      e := by
  have hwe : w * e ≤ w := by nlinarith
  have hwe' : w * e ≤ e := by nlinarith
  have g1 : soft α ![(0 : ℝ), 2⁻¹] 0 ≤ w * e / 8 := by
    refine (soft_le α _ 0 1).trans (le_trans (le_of_eq ?_) hE)
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have d1 : w * soft α ![(0 : ℝ), 2⁻¹] 1 + (1 - w) * soft α ![(1 : ℝ), 0] 1 ≤ 1 := by
    have a1 := mul_le_mul_of_nonneg_left (soft_two α ![(0 : ℝ), 2⁻¹]).2.2.2 h0.le
    have a2 := mul_le_mul_of_nonneg_left (soft_two α ![(1 : ℝ), 0]).2.2.2
      (by linarith : (0 : ℝ) ≤ 1 - w)
    linarith
  have g2 : soft α
      ![(w * soft α ![(0 : ℝ), 2⁻¹] 1 + (1 - w) * soft α ![(1 : ℝ), 0] 1) * 2⁻¹, 1] 0 ≤
        w * e / 8 := by
    refine (soft_le α _ 0 1).trans (le_trans (Real.exp_le_exp.2 ?_) hE)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc α * _ ≤ α * -(1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = _ := by ring
  have g3 : soft α ![w * soft α ![(0 : ℝ), 2⁻¹] 0 + (1 - w) * soft α ![(1 : ℝ), 0] 0,
      1 - 3 * w / 4] 0 ≤ e / 2 := by
    refine (soft_le α _ 0 1).trans (le_trans (Real.exp_le_exp.2 ?_) hF)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have a1 := mul_le_mul_of_nonneg_left g1 h0.le
    have a2 := mul_le_mul_of_nonneg_left (soft_two α ![(1 : ℝ), 0]).2.2.1
      (by linarith : (0 : ℝ) ≤ 1 - w)
    have a3 : w * (w * e / 8) ≤ w / 8 := by nlinarith [mul_pos h0 he0]
    have g4 : w * soft α ![(0 : ℝ), 2⁻¹] 0 + (1 - w) * soft α ![(1 : ℝ), 0] 0 -
        (1 - 3 * w / 4) ≤ -(w / 8) := by linarith
    calc α * _ ≤ α * -(w / 8) := mul_le_mul_of_nonneg_left g4 hα.le
      _ = _ := by ring
  rw [(soft_two α ![(w * soft α ![(0 : ℝ), 2⁻¹] 1 + (1 - w) * soft α ![(1 : ℝ), 0] 1) * 2⁻¹,
      1]).1,
    (soft_two α ![w * soft α ![(0 : ℝ), 2⁻¹] 0 + (1 - w) * soft α ![(1 : ℝ), 0] 0,
      1 - 3 * w / 4]).1]
  have a3 := mul_le_mul_of_nonneg_left g2 h0.le
  have a4 := mul_le_mul_of_nonneg_left g3 (by linarith : (0 : ℝ) ≤ 1 - w)
  have a5 : w * (w * e / 8) ≤ e / 8 := by nlinarith [mul_pos h0 he0]
  have a6 : (1 - w) * (e / 2) ≤ e / 2 := by nlinarith [mul_pos h0 he0]
  linarith

/-- **the true values of the two persons in the example.** The first one values only the end `none`,
where the play is stopped, with 1. The second one values the first action of the second choice with
1, stopping with `1 − 3 w / 4` and the second action with 0.

* `w`: the weight of the first person

The result is a number between 0 and 1 for each person and end. -/
noncomputable def truth (w : ℝ) : Fin 2 → Option (Fin 2) → ℝ := fun i o =>
  if i = 0 then (if o = none then 1 else 0)
  else (if o = none then 1 - 3 * w / 4 else if o = some 0 then 1 else 0)

/-- **another report of the first person in the example**: stopping is worth 1, the first action of
the second choice nothing, the second action `1/2`.

The result is a number for each end. -/
noncomputable def threat : Option (Fin 2) → ℝ := fun o =>
  if o = none then 1 else if o = some 0 then 0 else 2⁻¹

/-- **with a new lot in every choice a person with a small weight can get almost everything by a
report that works as a threat**: "if the play goes on, my lots will choose what you do not want".

* `h0`, `h1`, `hε`: `0 < w`; `w < 1`; `0 < ε`
* `w`: the weight of the first person (implicit), with `h0`, `h1`: between 0 and 1
* `ε`: how near (implicit), with `hε`: positive

The result: there is a strength for which the first person gets at most `w + ε` with the true report
and at least `1 − ε` with the other one. -/
theorem each_threat {w : ℝ} (h0 : 0 < w) (h1 : w < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧
      lotEach (fun _ => α) ![w, 1 - w] (truth w) (goOn 1) (truth w 0) ≤ w + ε ∧
      1 ≤ lotEach (fun _ => α) ![w, 1 - w] (Function.update (truth w) 0 threat) (goOn 1)
        (truth w 0) + ε := by
  obtain ⟨α, hα, hE, hF⟩ := threat_strength h0 (lt_min hε one_pos)
  have he0 : 0 < min ε 1 := lt_min hε one_pos
  have he1 : min ε 1 ≤ 1 := min_le_right _ _
  have heε : min ε 1 ≤ ε := min_le_left _ _
  refine ⟨α, hα, ?_, ?_⟩
  · have h := each_goOn (fun _ => α) ![w, 1 - w] (truth w) (truth w 0)
    simp only [Fin.sum_univ_two] at h
    rw [h]
    simp [truth]
    exact (threat_truth h0 h1 he0 he1 hα hE hF).trans (by linarith)
  · have h := each_goOn (fun _ => α) ![w, 1 - w] (Function.update (truth w) 0 threat) (truth w 0)
    simp only [Fin.sum_univ_two] at h
    rw [h]
    simp [truth, threat]
    exact (threat_lie h0 h1 he0 he1 hα hE hF).trans (by linarith)

/-- the values in the example are between 0 and 1.

* `h0`, `h1`: `0 < w`; `w < 1`
* `w`: the weight of the first person (implicit), with `h0`, `h1`: between 0 and 1

The result: the inequalities for the true values and for the other report. -/
theorem threat_values {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    (∀ i o, 0 ≤ truth w i o ∧ truth w i o ≤ 1) ∧ ∀ o, 0 ≤ threat o ∧ threat o ≤ 1 := by
  refine ⟨fun i o => ?_, fun o => ?_⟩
  · simp only [truth]
    split_ifs <;> constructor <;> linarith
  · simp only [threat]
    split_ifs <;> constructor <;> norm_num

/-- with a new lot in every choice the mean at the end of `c u` is `c` times the mean of `u`.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person
* `x`: the reported values of each person
* `c`: the factor
* `T`: the play
* `u`: a number for each end

The result is the equation. -/
theorem each_mul [Fintype I] (α w : I → ℝ) (x : I → Ω → ℝ) (c : ℝ) :
    ∀ (T : Course Ω) (u : Ω → ℝ), lotEach α w x T (fun ω => c * u ω) = c * lotEach α w x T u
  | done _, _ => rfl
  | robot n next, u => by
      simp only [lotEach, mul_sum]
      exact sum_congr rfl fun k _ => by rw [each_mul α w x c (next k) u]; ring
  | chance n p next, u => by
      simp only [lotEach, mul_sum]
      exact sum_congr rfl fun k _ => by rw [each_mul α w x c (next k) u]; ring

/-- **with a new lot in every choice, too, exaggerating is the same as being helped with a greater
strength.**

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person
* `c`: the factor of each person
* `x`: the reported values of each person
* `T`: the play
* `u`: a number for each end

The result is the equation. -/
theorem each_scale [Fintype I] (α w c : I → ℝ) (x : I → Ω → ℝ) :
    ∀ (T : Course Ω) (u : Ω → ℝ),
      lotEach α w (fun i ω => c i * x i ω) T u = lotEach (fun i => α i * c i) w x T u
  | done _, _ => rfl
  | robot n next, u => by
      have h : ∀ i, soft (α i) (fun j => lotEach α w (fun i ω => c i * x i ω) (next j)
          (fun ω => c i * x i ω)) =
          soft (α i * c i) fun j => lotEach (fun i => α i * c i) w x (next j) (x i) := by
        intro i
        funext k
        simp only [soft, each_scale α w c x, each_mul, mul_assoc]
      rw [lotEach, lotEach]
      refine sum_congr rfl fun k _ => ?_
      rw [each_scale α w c x (next k) u]
      congr 1
      exact sum_congr rfl fun i _ => by rw [h i]
  | chance n p next, u => by
      simp only [lotEach, each_scale α w c x]

/-- **with a new lot in every choice a report can have a say greater than the weight**, whatever the
strengths are: two persons, the first with a weight below 1/2.

* `hα`, `h0`, `h1`: `∀ (i : Fin 2), 0 < α i`; `0 < w`; `w < 1 / 2`
* `α`: the strength of each person (implicit), with `hα`: positive
* `w`: the weight of the first person (implicit), with `h0`, `h1`: positive and below 1/2

The result: `SmallSayOnPlay` fails. -/
theorem each_not_smallSay {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i) {w : ℝ} (h0 : 0 < w)
    (h1 : w < 1 / 2) :
    ¬ SmallSayOnPlay ![w, 1 - w] (lotEach α ![w, 1 - w] : Helps (Fin 2) (Option (Fin 2))) := by
  intro h
  obtain ⟨β, hβ, hT, hL⟩ :=
    each_threat h0 (by linarith : w < 1) (by linarith : (0 : ℝ) < (1 - 2 * w) / 4)
  have ok : (goOn 1).Ok := by
    intro k
    show (if k = 0 then later 1 else done none).Ok
    split_ifs
    exacts [fun _ => trivial, trivial]
  have e1 : (fun i => α i * (β / α i)) = fun _ => β := by
    funext i
    have := (hα i).ne'
    field_simp
  have hy : Function.update (fun i ω => β / α i * truth w i ω) 0 (fun ω => β / α 0 * threat ω) =
      fun i ω => β / α i * Function.update (truth w) 0 threat i ω := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]
  have h2 := h (fun i ω => β / α i * truth w i ω) (goOn 1) ok 0 (fun ω => β / α 0 * threat ω)
    (truth w 0) ((threat_values h0 (by linarith)).1 0)
  rw [hy, each_scale α _ (fun i => β / α i), each_scale α _ (fun i => β / α i), e1] at h2
  have h3 := (le_abs_self _).trans h2
  simp only [Matrix.cons_val_zero] at h3
  linarith

end Course

end SafeAgents.Constrained
