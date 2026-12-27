import Trial.Rules.PrincipalsPlayGain
import Trial.Rules.PrincipalsPlayShare

/-!
# Taking turns: ways to help several persons that remember who has been helped

A **schedule** says whom the robot helps in its first, second, … choice. In each choice the robot
does what it would do if it helped this person alone from now on (`tour`). Several schedules can be
drawn by lot before the play (`turns`). So the robot can take turns, draw a new person now and then,
or stay with one person for ever. The last one is the lot before the play of `PrincipalsPlay.lean`
(`turns_const`). If the next person depends only on who has been helped before and on chance, not on
what happens in the play, then the persons in the first `K` choices are a random list, so for plays
with at most `K` choices each such way is of this form (`PrincipalsTurnsAll.lean`).

What a person can expect in a play with `K` choices:

* **`turns_say`**: the say of a person, that is, how much a report can change the probability of an
  event, is at most the chance that the person is helped at least once (`sometime`).
* **`turns_share`**: a person gets at least the share `always` of what the robot would do for them
  alone, where `always` is the chance that this person is helped in every choice.

`PrincipalsTurnsVeto.lean` shows that neither bound can be improved, `PrincipalsTurnsIff.lean` what
follows from it.

Definitions: `tour`, `turns`, `choices`, `sometime`, `always`.
-/

namespace SafeAgents.Constrained.Course

open Finset

variable {Ω I S : Type}

/-- **the robot helps by a schedule**: in each choice it does what it would do if it helped the next
person of the list alone from now on. The result is the mean at the end.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of the help for each person
* `x`: for each person, how good each end is

The result: for a play, a list that says whom the robot helps in the first, second, … choice, and a
value for each end, the mean of this value. -/
noncomputable def tour (α : I → ℝ) (x : I → Ω → ℝ) : Course Ω → (ℕ → I) → (Ω → ℝ) → ℝ
  | done ω, _, u => u ω
  | robot _ next, h, u =>
      ∑ k, soft (α (h 0)) (fun j => alone (α (h 0)) (x (h 0)) (next j) (x (h 0))) k *
        tour α x (next k) (fun t => h (t + 1)) u
  | chance _ p next, h, u => ∑ k, p k * tour α x (next k) h u

/-- **the robot draws a schedule by lot and helps by it.**

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `α`: the strength of the help for each person
* `σ`: the chance of each schedule
* `h`: for each schedule, who is helped in the first, second, … choice of the robot

The result is a way to help several persons. -/
noncomputable def turns [Fintype S] (α : I → ℝ) (σ : S → ℝ) (h : S → ℕ → I) : Helps I Ω :=
  fun x T u => ∑ s, σ s * tour α x T (h s) u

/-- the greatest number of choices that the robot can have on a way through the play.

* `Ω`: the ends of the play (implicit)

The result is a number for each play. -/
def choices : Course Ω → ℕ
  | done _ => 0
  | robot _ next => (univ.sup fun k => choices (next k)) + 1
  | chance _ _ next => univ.sup fun k => choices (next k)

open Classical in
/-- the chance that person `i` is helped in at least one of the first `K` choices.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `σ`: the chance of each schedule
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `K`: a number of choices
* `i`: a person

The result is a number. -/
noncomputable def sometime [Fintype S] (σ : S → ℝ) (h : S → ℕ → I) (K : ℕ) (i : I) : ℝ :=
  ∑ s, if ∃ t < K, h s t = i then σ s else 0

open Classical in
/-- the chance that person `i` is helped in all of the first `K` choices.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `σ`: the chance of each schedule
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `K`: a number of choices
* `i`: a person

The result is a number. -/
noncomputable def always [Fintype S] (σ : S → ℝ) (h : S → ℕ → I) (K : ℕ) (i : I) : ℝ :=
  ∑ s, if ∀ t < K, h s t = i then σ s else 0

/-- if the list has only one person, then the robot helps this person alone.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of the help for each person
* `x`: for each person, how good each end is
* `i`: a person
* `T`: the play
* `u`: a value for each end

The result: for each play and each value of the ends the two means are equal. -/
theorem tour_const (α : I → ℝ) (x : I → Ω → ℝ) (i : I) :
    ∀ (T : Course Ω) (u : Ω → ℝ), tour α x T (fun _ => i) u = alone (α i) (x i) T u
  | done _, _ => rfl
  | robot _ next, u => sum_congr rfl fun k _ => by rw [tour_const α x i (next k) u]
  | chance _ _ next, u => sum_congr rfl fun k _ => by rw [tour_const α x i (next k) u]

/-- how the robot helps depends only on the first choices of the list, as many as the play can have,
and on the wishes of the persons who are helped there.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of the help for each person
* `x`: for each person, how good each end is
* `x'`: other wishes
* `T`: the play
* `h`: a list of persons, for the first, second, … choice
* `h'`: another list
* `u`: a value for each end

The result: for each play and two lists that agree so far, with the same wishes of the persons on
them, the means are equal. -/
theorem tour_congr (α : I → ℝ) (x x' : I → Ω → ℝ) :
    ∀ (T : Course Ω) (h h' : ℕ → I) (u : Ω → ℝ),
      (∀ t < choices T, h' t = h t ∧ x' (h t) = x (h t)) → tour α x' T h' u = tour α x T h u
  | done _, _, _, _, _ => rfl
  | robot n next, h, h', u, e => by
      have h0 := e 0 (Nat.succ_pos _)
      simp only [tour, h0.1, h0.2]
      refine sum_congr rfl fun k _ => ?_
      rw [tour_congr α x x' (next k) (fun t => h (t + 1)) (fun t => h' (t + 1)) u fun t ht =>
        e (t + 1) (Nat.succ_lt_succ (lt_of_lt_of_le ht
          (le_sup (f := fun k => choices (next k)) (mem_univ k))))]
  | chance n p next, h, h', u, e => by
      simp only [tour]
      refine sum_congr rfl fun k _ => ?_
      rw [tour_congr α x x' (next k) h h' u fun t ht => e t (lt_of_lt_of_le ht
        (le_sup (f := fun k => choices (next k)) (mem_univ k)))]

/-- the mean of a value lies between bounds for the value.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of the help for each person
* `x`: for each person, how good each end is
* `hu`: `∀ (ω : Ω), m ≤ u ω ∧ u ω ≤ b`
* `u`: a value for each end (implicit), with `hu`: between the bounds
* `m`, `b`: the bounds (implicit)
* `T`: the play (implicit)

The result: for each play and each list, the mean lies between the bounds. -/
theorem tour_between (α : I → ℝ) (x : I → Ω → ℝ) {u : Ω → ℝ} {m b : ℝ}
    (hu : ∀ ω, m ≤ u ω ∧ u ω ≤ b) :
    ∀ {T : Course Ω}, T.Ok → ∀ h : ℕ → I, m ≤ tour α x T h u ∧ tour α x T h u ≤ b
  | done ω, _, _ => hu ω
  | robot _ _, hT, _ => mean_between (soft_law _ _) fun k => tour_between α x hu (hT k) _
  | chance _ _ _, hT, h => mean_between hT.1 fun k => tour_between α x hu (hT.2 k) h

/-- the mean of a value is at least a lower bound of the value.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of the help for each person
* `x`: for each person, how good each end is
* `hu`: `∀ (ω : Ω), m ≤ u ω`
* `u`: a value for each end (implicit), with `hu`: at least `m`
* `m`: the bound (implicit)
* `T`: the play (implicit)

The result: for each play and each list, the mean is at least the bound. -/
theorem le_tour (α : I → ℝ) (x : I → Ω → ℝ) {u : Ω → ℝ} {m : ℝ} (hu : ∀ ω, m ≤ u ω) :
    ∀ {T : Course Ω}, T.Ok → ∀ h : ℕ → I, m ≤ tour α x T h u
  | done ω, _, _ => hu ω
  | robot n next, hT, h => by
      have h1 : ∑ k, soft (α (h 0)) (fun j => alone (α (h 0)) (x (h 0)) (next j) (x (h 0))) k *
          m ≤ tour α x (robot n next) h u :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_tour α x hu (hT k) _)
          ((soft_law _ _).1 k)
      rwa [← sum_mul, (soft_law _ _).2, one_mul] at h1
  | chance n p next, hT, h => by
      have h1 : ∑ k, p k * m ≤ tour α x (chance n p next) h u :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_tour α x hu (hT.2 k) _) (hT.1.1 k)
      rwa [← sum_mul, hT.1.2, one_mul] at h1

/-- **one lot before the play is a schedule by lot**: the lists that name one person for ever, each
with the weight of the person as its chance.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `w`: the weight of each person
* `x`: for each person, how good each end is
* `T`: the play
* `u`: a value for each end

The result: the two ways give the same mean. -/
theorem turns_const [Fintype I] (α w : I → ℝ) (x : I → Ω → ℝ) (T : Course Ω) (u : Ω → ℝ) :
    turns α w (fun i _ => i) x T u = lotOnce α w x T u :=
  sum_congr rfl fun i _ => by rw [tour_const]

/-- **what a report can change**: if a person reports something else, then the probability of an
event changes by at most the chance that this person is helped at least once in the play.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `α`: the strength of the help for each person
* `hσ`: `∀ (s : S), 0 ≤ σ s`
* `σ`: the chance of each schedule (implicit), with `hσ`: not negative
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `x`: for each person, how good each end is
* `hT`: `T.Ok`
* `T`: the play (implicit), with `hT`: its chances are laws
* `i`: a person
* `y`: another report of this person
* `hu`: `∀ (ω : Ω), 0 ≤ u ω ∧ u ω ≤ 1`
* `u`: a value between 0 and 1 for each end (implicit), for example 1 on an event and 0 elsewhere

The result is the inequality. -/
theorem turns_say [Fintype S] [DecidableEq I] (α : I → ℝ) {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    (h : S → ℕ → I) (x : I → Ω → ℝ) {T : Course Ω} (hT : T.Ok) (i : I) (y : Ω → ℝ) {u : Ω → ℝ}
    (hu : ∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) :
    |turns α σ h (Function.update x i y) T u - turns α σ h x T u| ≤
      sometime σ h (choices T) i := by
  rw [turns, turns, ← sum_sub_distrib, sometime]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hσ s)]
  split_ifs with hs
  · have h1 := tour_between α x hu hT (h s)
    have h2 := tour_between α (Function.update x i y) hu hT (h s)
    exact (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (hσ s)).trans
      (mul_one _).le
  · rw [tour_congr α x (Function.update x i y) T (h s) (h s) u fun t ht =>
      ⟨rfl, Function.update_of_ne (fun e => hs ⟨t, ht, e⟩) _ _⟩, sub_self, abs_zero, mul_zero]

/-- **the share of a person**: above the least value `m`, person `i` gets at least the chance to be
helped in every choice of the play times what the robot would do for them alone.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `α`: the strength of the help for each person
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `x`: for each person, how good each end is
* `hT`: `T.Ok`
* `T`: the play (implicit), with `hT`: its chances are laws
* `i`: a person
* `hm`: `∀ (ω : Ω), m ≤ x i ω`
* `m`: a lower bound for the values of this person (implicit)

The result is the inequality. -/
theorem turns_share [Fintype S] (α : I → ℝ) {σ : S → ℝ} (hσ : IsLaw σ) (h : S → ℕ → I)
    (x : I → Ω → ℝ) {T : Course Ω} (hT : T.Ok) (i : I) {m : ℝ} (hm : ∀ ω, m ≤ x i ω) :
    always σ h (choices T) i * (alone (α i) (x i) T (x i) - m) ≤ turns α σ h x T (x i) - m := by
  have e : turns α σ h x T (x i) - m = ∑ s, σ s * (tour α x T (h s) (x i) - m) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hσ.2, one_mul, turns]
  rw [e, always, sum_mul]
  refine sum_le_sum fun s _ => ?_
  split_ifs with hs
  · rw [← tour_const α x i T (x i), ← tour_congr α x x T (fun _ => i) (h s) (x i) fun t ht =>
      ⟨hs t ht, rfl⟩]
  · rw [zero_mul]
    exact mul_nonneg (hσ.1 s) (sub_nonneg.2 (le_tour α x hm hT _))

/-- the chances to be helped in all of the first `K` choices add up to at most 1.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `hK`: `0 < K`
* `K`: a number of choices (implicit), with `hK`: at least one

The result is the inequality. -/
theorem always_sum_le [Fintype S] [Fintype I] {σ : S → ℝ} (hσ : IsLaw σ) (h : S → ℕ → I) {K : ℕ}
    (hK : 0 < K) : ∑ i, always σ h K i ≤ 1 := by
  classical
  simp only [always]
  rw [sum_comm, ← hσ.2]
  refine sum_le_sum fun s _ => ?_
  rw [← sum_filter]
  have h1 : ({i | ∀ t < K, h s t = i} : Finset I) ⊆ {h s 0} := fun i hi =>
    mem_singleton.2 ((mem_filter.1 hi).2 0 hK).symm
  refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => hσ.1 s).trans ?_
  rw [sum_singleton]

/-- somebody is helped always, or somebody else is helped at least once.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `K`: a number of choices
* `i`: a person

The result: the chance that person `i` is helped always is at least 1 minus the sum of the chances
of the others to be helped at least once. -/
theorem always_ge [Fintype S] [Fintype I] [DecidableEq I] {σ : S → ℝ} (hσ : IsLaw σ)
    (h : S → ℕ → I) (K : ℕ) (i : I) :
    1 - ∑ j ∈ univ.erase i, sometime σ h K j ≤ always σ h K i := by
  classical
  have key : ∑ s, σ s ≤ ∑ s, ((if ∀ t < K, h s t = i then σ s else 0) +
      ∑ j ∈ univ.erase i, if ∃ t < K, h s t = j then σ s else 0) := by
    refine sum_le_sum fun s _ => ?_
    have h0 : ∀ j ∈ univ.erase i, 0 ≤ if ∃ t < K, h s t = j then σ s else 0 := fun j _ => by
      split_ifs
      · exact hσ.1 s
      · exact le_rfl
    split_ifs with hs
    · exact le_add_of_nonneg_right (sum_nonneg h0)
    · push Not at hs
      obtain ⟨t, ht, hne⟩ := hs
      rw [zero_add]
      refine le_trans ?_ (single_le_sum h0 (mem_erase.2 ⟨hne, mem_univ _⟩))
      rw [ite_eq_left ⟨t, ht, rfl⟩]
  rw [sum_add_distrib, sum_comm, hσ.2] at key
  have key' : 1 ≤ always σ h K i + ∑ j ∈ univ.erase i, sometime σ h K j := by
    simp only [always, sometime]
    convert key
  linarith

/-- if the chances to be helped in all of the first `K` choices are weights that add up to 1, then
the schedule is one lot before the play, for all plays with at most `K` choices.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person (implicit)
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot (implicit)
* `hK`: `0 < K`
* `K`: a number of choices (implicit), with `hK`: at least one
* `h1`: `∑ i, w i = 1`
* `hw`: `∀ (i : I), always σ h K i = w i`
* `w`: the weight of each person (implicit), with `h1`: they add up to 1
* `x`: for each person, how good each end is
* `hT`: `T.choices ≤ K`
* `T`: the play (implicit), with `hT`: at most `K` choices
* `u`: a value for each end

The result: the two ways give the same mean. -/
theorem turns_eq_lotOnce [Fintype S] [Fintype I] {α : I → ℝ} {σ : S → ℝ} (hσ : IsLaw σ)
    {h : S → ℕ → I} {K : ℕ} (hK : 0 < K) {w : I → ℝ} (h1 : ∑ i, w i = 1)
    (hw : ∀ i, always σ h K i = w i) (x : I → Ω → ℝ) {T : Course Ω} (hT : choices T ≤ K)
    (u : Ω → ℝ) : turns α σ h x T u = lotOnce α w x T u := by
  classical
  have h0 : ∀ s, (∑ i, if ∀ t < K, h s t = i then σ s else 0) ≤ σ s := fun s => by
    rw [← sum_filter]
    have h1 : ({i | ∀ t < K, h s t = i} : Finset I) ⊆ {h s 0} := fun i hi =>
      mem_singleton.2 ((mem_filter.1 hi).2 0 hK).symm
    refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => hσ.1 s).trans ?_
    rw [sum_singleton]
  have h2 : ∑ s, (∑ i, if ∀ t < K, h s t = i then σ s else 0) = ∑ s, σ s := by
    rw [sum_comm, hσ.2, ← h1]
    exact sum_congr rfl fun i _ => hw i
  have h3 := (sum_eq_sum_iff_of_le fun s _ => h0 s).1 h2
  have h4 : ∀ s, σ s * tour α x T (h s) u =
      ∑ i, (if ∀ t < K, h s t = i then σ s else 0) * alone (α i) (x i) T u := by
    intro s
    refine (congrArg (· * _) (h3 s (mem_univ s)).symm).trans ((sum_mul _ _ _).trans ?_)
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hs
    · rw [← tour_const α x i T u, tour_congr α x x T (fun _ => i) (h s) u fun t ht =>
        ⟨hs t (lt_of_lt_of_le ht hT), rfl⟩]
    · rw [zero_mul, zero_mul]
  rw [turns, sum_congr rfl fun s _ => h4 s, sum_comm, lotOnce]
  exact sum_congr rfl fun i _ => by rw [← sum_mul, ← hw i, always]

end SafeAgents.Constrained.Course
