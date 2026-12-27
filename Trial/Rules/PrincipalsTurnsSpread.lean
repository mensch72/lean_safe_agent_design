import Trial.Rules.PrincipalsTurns

/-!
# What taking turns is good for: less risk in separate choices

A play can consist of **separate choices** (`series`): `K` choices one after the other, each with
the same options, and the value of the end for a person is the sum of what each choice brings
(`total`). Then what the robot does in one choice depends only on who is helped there
(`series_choice`).

* **`turns_mean`**: on average a person gets the sum over the choices of what the choice brings if
  person `j` is helped (`gain`), weighted with the chance that `j` is helped there (`chanceAt`). So
  all schedules with the same chances in each choice are equally good on average. One lot before the
  play is one of them, a new lot before each choice, a lot that is drawn again now and then
  (`PrincipalsTurnsRenew.lean`) and strict turns with a random start are others.
* **`turns_spread`**: the mean square distance from a number `c` is a part that depends only on
  these chances (`noise`: the robot helps softly, so what it does is random) plus the mean square
  distance of what the schedule brings.
* **`turns_spread_le`**: if the same choice comes `K` times, then among all schedules with the same
  chances one lot before the play has the greatest mean square distance, from any number.
  `convex_le_lot`: what the schedule brings has the greatest mean of every convex function for one
  lot, so one lot is the most risky schedule in this sense.
* **`inTurn_spread`**: two persons who take strict turns, with a coin for who begins, over `2 m`
  choices: only the noise is left, `m` times a number. For one lot by a coin `m² (g 0 - g 1)²` is
  added, where `g j` is what a choice brings if `j` is helped.

Definitions: `series`, `total`, `gain`, `noise`, `chanceAt`, `inTurn`.
-/

namespace SafeAgents.Constrained.Course

open Finset

variable {I S : Type} {n : ℕ}

/-- **separate choices one after the other**: the robot chooses `k` times among the same options.
The end is the list of the options that were taken, the last one first.

* `n`: one less than the number of options in each choice

The result: for the number of choices that are left and the options taken so far, a play. -/
def series (n : ℕ) : ℕ → List (Fin (n + 1)) → Course (List (Fin (n + 1)))
  | 0, l => done l
  | k + 1, l => robot n fun a => series n k (a :: l)

/-- the value of a list of options for a person: the sum of what each choice brings.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `y`: for each person and each choice, how good each option is
* `i`: a person

The result: a number for each list of options. -/
def total (y : I → ℕ → Fin (n + 1) → ℝ) (i : I) : List (Fin (n + 1)) → ℝ
  | [] => 0
  | a :: l => y i l.length a + total y i l

/-- **what a choice brings on average** for person `i` if person `j` is helped.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each person
* `y`: for each person and each choice, how good each option is
* `t`: which choice it is
* `j`: the person who is helped
* `i`: the person for whom the value is

The result is a number. -/
noncomputable def gain (α : I → ℝ) (y : I → ℕ → Fin (n + 1) → ℝ) (t : ℕ) (j i : I) : ℝ :=
  ∑ a, soft (α j) (y j t) a * y i t a

/-- how much what a choice brings for person `i` differs from its mean if person `j` is helped: the
mean square distance. It is not zero since the help is soft.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each person
* `y`: for each person and each choice, how good each option is
* `t`: which choice it is
* `j`: the person who is helped
* `i`: the person for whom the value is

The result is a number. -/
noncomputable def noise (α : I → ℝ) (y : I → ℕ → Fin (n + 1) → ℝ) (t : ℕ) (j i : I) : ℝ :=
  ∑ a, soft (α j) (y j t) a * (y i t a - gain α y t j i) ^ 2

open Classical in
/-- the chance that person `j` is helped in choice `t`.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `σ`: the chance of each schedule
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `t`: which choice it is, from 0
* `j`: a person

The result is a number. -/
noncomputable def chanceAt [Fintype S] (σ : S → ℝ) (h : S → ℕ → I) (t : ℕ) (j : I) : ℝ :=
  ∑ s, if h s t = j then σ s else 0

/-- adding the same number to all values does not change a soft choice.

* `n`: one less than the number of options (implicit)
* `a`: the strength of the help
* `c`: the number that is added
* `q`: the value of each option

The result is the equation. -/
theorem soft_add (a c : ℝ) (q : Fin (n + 1) → ℝ) : soft a (fun k => q k + c) = soft a q := by
  funext k
  simp only [soft, mul_add, Real.exp_add, ← sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-- the mean of a value plus a number.

* `n`: one less than the number of values (implicit)
* `hp`: `IsLaw p`
* `p`: a law (implicit), with `hp`
* `f`: the values
* `c`: the number that is added

The result is the equation. -/
theorem mean_shift {p : Fin (n + 1) → ℝ} (hp : IsLaw p) (f : Fin (n + 1) → ℝ) (c : ℝ) :
    ∑ a, p a * (f a + c) = ∑ a, p a * f a + c := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]

/-- what person `j` gets in separate choices if the robot helps this person alone.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each person
* `y`: for each person and each choice, how good each option is
* `j`: a person
* `k`: the number of choices that are left
* `l`: the options that have been taken so far, the last one first

The result: the sum of what the choices bring, for each number of choices and each list so far. -/
theorem alone_series (α : I → ℝ) (y : I → ℕ → Fin (n + 1) → ℝ) (j : I) :
    ∀ (k : ℕ) (l : List (Fin (n + 1))),
      alone (α j) (total y j) (series n k l) (total y j) =
        total y j l + ∑ s ∈ range k, gain α y (l.length + s) j j
  | 0, l => by simp [series, alone]
  | k + 1, l => by
      have e : (fun a => alone (α j) (total y j) (series n k (a :: l)) (total y j)) =
          fun a => y j l.length a +
            (total y j l + ∑ s ∈ range k, gain α y (l.length + 1 + s) j j) := by
        funext a
        rw [alone_series α y j k (a :: l), total, List.length_cons, add_assoc]
      show ∑ a, soft (α j) (fun a => alone (α j) (total y j) (series n k (a :: l)) (total y j)) a *
        (fun a => alone (α j) (total y j) (series n k (a :: l)) (total y j)) a = _
      rw [e, soft_add, mean_shift (soft_law _ _), sum_range_succ']
      have h : ∀ s, l.length + 1 + s = l.length + (s + 1) := fun s => by omega
      simp only [h, gain, add_zero]
      ring

/-- **in separate choices, what the robot does in one choice does not depend on the others.**

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each person
* `y`: for each person and each choice, how good each option is
* `j`: the person who is helped
* `k`: the number of choices after this one
* `l`: the options that have been taken so far, the last one first

The result: it takes each option with the same probability as in this choice alone. -/
theorem series_choice (α : I → ℝ) (y : I → ℕ → Fin (n + 1) → ℝ) (j : I) (k : ℕ)
    (l : List (Fin (n + 1))) :
    soft (α j) (fun a => alone (α j) (total y j) (series n k (a :: l)) (total y j)) =
      soft (α j) (y j l.length) := by
  rw [← soft_add (α j) (total y j l + ∑ s ∈ range k, gain α y (l.length + 1 + s) j j)
    (y j l.length)]
  congr 1
  funext a
  rw [alone_series α y j k (a :: l), total, List.length_cons, add_assoc]

/-- what person `i` gets on average in separate choices if the robot helps by a list of persons.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each person
* `y`: for each person and each choice, how good each option is
* `i`: a person
* `k`: the number of choices that are left
* `l`: the options that have been taken so far, the last one first
* `h`: who is helped in the next choices

The result: the sum of what the choices bring, for each number of choices, each list so far and each
list of persons. -/
theorem tour_series (α : I → ℝ) (y : I → ℕ → Fin (n + 1) → ℝ) (i : I) :
    ∀ (k : ℕ) (l : List (Fin (n + 1))) (h : ℕ → I),
      tour α (total y) (series n k l) h (total y i) =
        total y i l + ∑ s ∈ range k, gain α y (l.length + s) (h s) i
  | 0, l, h => by simp [series, tour]
  | k + 1, l, h => by
      show ∑ a, soft (α (h 0)) (fun a => alone (α (h 0)) (total y (h 0)) (series n k (a :: l))
        (total y (h 0))) a * tour α (total y) (series n k (a :: l)) (fun t => h (t + 1))
          (total y i) = _
      rw [series_choice, sum_congr rfl fun a _ => by
        rw [tour_series α y i k (a :: l) fun t => h (t + 1), total, List.length_cons, add_assoc],
        mean_shift (soft_law _ _), sum_range_succ']
      have e : ∀ s, l.length + 1 + s = l.length + (s + 1) := fun s => by omega
      simp only [e, gain, add_zero]
      ring

/-- the mean of the square of a value plus a number: the mean square distance from the mean, plus
the square of the mean plus the number.

* `n`: one less than the number of values (implicit)
* `hp`: `IsLaw p`
* `p`: a law (implicit), with `hp`
* `f`: the values
* `c`: the number that is added

The result is the equation. -/
theorem mean_square {p : Fin (n + 1) → ℝ} (hp : IsLaw p) (f : Fin (n + 1) → ℝ) (c : ℝ) :
    ∑ a, p a * (f a + c) ^ 2 =
      ∑ a, p a * (f a - ∑ b, p b * f b) ^ 2 + (∑ b, p b * f b + c) ^ 2 := by
  set m := ∑ b, p b * f b with hm
  have e : ∀ a, p a * (f a + c) ^ 2 =
      p a * (f a - m) ^ 2 + (2 * (m + c) * (p a * f a) + (c ^ 2 - m ^ 2) * p a) := fun a => by
    ring
  rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← hm,
    hp.2]
  ring

/-- the mean square distance of what person `i` gets in separate choices from a number.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each person
* `y`: for each person and each choice, how good each option is
* `i`: a person
* `c`: the number
* `k`: the number of choices that are left
* `l`: the options that have been taken so far, the last one first
* `h`: who is helped in the next choices

The result: the noise of all choices plus the square of the distance of the mean. -/
theorem tour_series_sq (α : I → ℝ) (y : I → ℕ → Fin (n + 1) → ℝ) (i : I) (c : ℝ) :
    ∀ (k : ℕ) (l : List (Fin (n + 1))) (h : ℕ → I),
      tour α (total y) (series n k l) h (fun l => (total y i l - c) ^ 2) =
        ∑ s ∈ range k, noise α y (l.length + s) (h s) i +
          (total y i l + ∑ s ∈ range k, gain α y (l.length + s) (h s) i - c) ^ 2
  | 0, l, h => by simp [series, tour]
  | k + 1, l, h => by
      show ∑ a, soft (α (h 0)) (fun a => alone (α (h 0)) (total y (h 0)) (series n k (a :: l))
        (total y (h 0))) a * tour α (total y) (series n k (a :: l)) (fun t => h (t + 1))
          (fun l => (total y i l - c) ^ 2) = _
      have e : ∀ s, l.length + 1 + s = l.length + (s + 1) := fun s => by omega
      have e2 : ∀ a, tour α (total y) (series n k (a :: l)) (fun t => h (t + 1))
          (fun l => (total y i l - c) ^ 2) = (y i l.length a + (total y i l +
            ∑ s ∈ range k, gain α y (l.length + (s + 1)) (h (s + 1)) i - c)) ^ 2 +
              ∑ s ∈ range k, noise α y (l.length + (s + 1)) (h (s + 1)) i := fun a => by
        rw [tour_series_sq α y i c k (a :: l) fun t => h (t + 1), total, List.length_cons]
        simp only [e]
        ring
      rw [series_choice, sum_congr rfl fun a _ => by rw [e2 a], mean_shift (soft_law _ _),
        mean_square (soft_law _ _), sum_range_succ', sum_range_succ']
      simp only [gain, noise, add_zero]
      ring

/-- a mean over the persons who can be helped in a choice is a mean over the schedules.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `σ`: the chance of each schedule
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `t`: which choice it is
* `f`: a number for each person

The result is the equation. -/
theorem chance_sum [Fintype S] [Fintype I] (σ : S → ℝ) (h : S → ℕ → I) (t : ℕ) (f : I → ℝ) :
    ∑ j, chanceAt σ h t j * f j = ∑ s, σ s * f (h s t) := by
  classical
  simp only [chanceAt, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (h s t) (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), zero_mul])
    fun hj => absurd (mem_univ _) hj, ite_eq_left rfl]

/-- **in separate choices only the chances in each choice matter for the mean.**

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `σ`: the chance of each schedule
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `y`: for each person and each choice, how good each option is
* `K`: a number of choices
* `i`: a person

The result: the mean is the sum over the choices and the persons of chance times gain. -/
theorem turns_mean [Fintype S] [Fintype I] (α : I → ℝ) (σ : S → ℝ) (h : S → ℕ → I)
    (y : I → ℕ → Fin (n + 1) → ℝ) (K : ℕ) (i : I) :
    turns α σ h (total y) (series n K []) (total y i) =
      ∑ t ∈ range K, ∑ j, chanceAt σ h t j * gain α y t j i := by
  simp only [turns, tour_series, total, List.length_nil, zero_add, chance_sum,
    mul_sum]
  rw [sum_comm]

/-- **the mean square distance from a number in separate choices**: the noise, which depends only on
the chances in each choice, plus the mean square distance of what the schedules bring.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `σ`: the chance of each schedule
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `y`: for each person and each choice, how good each option is
* `K`: a number of choices
* `i`: a person
* `c`: the number

The result is the equation. -/
theorem turns_spread [Fintype S] [Fintype I] (α : I → ℝ) (σ : S → ℝ) (h : S → ℕ → I)
    (y : I → ℕ → Fin (n + 1) → ℝ) (K : ℕ) (i : I) (c : ℝ) :
    turns α σ h (total y) (series n K []) (fun l => (total y i l - c) ^ 2) =
      ∑ t ∈ range K, ∑ j, chanceAt σ h t j * noise α y t j i +
        ∑ s, σ s * (∑ t ∈ range K, gain α y t (h s t) i - c) ^ 2 := by
  simp only [turns, tour_series_sq, total, List.length_nil, zero_add, chance_sum,
    mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]

/-- the mean square distance is at least the noise.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `hσ`: `∀ (s : S), 0 ≤ σ s`
* `σ`: the chance of each schedule (implicit), with `hσ`: not negative
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `y`: for each person and each choice, how good each option is
* `K`: a number of choices
* `i`: a person
* `c`: the number

The result is the inequality. -/
theorem turns_spread_ge [Fintype S] [Fintype I] (α : I → ℝ) {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    (h : S → ℕ → I) (y : I → ℕ → Fin (n + 1) → ℝ) (K : ℕ) (i : I) (c : ℝ) :
    ∑ t ∈ range K, ∑ j, chanceAt σ h t j * noise α y t j i ≤
      turns α σ h (total y) (series n K []) (fun l => (total y i l - c) ^ 2) := by
  rw [turns_spread]
  exact le_add_of_nonneg_right (sum_nonneg fun s _ => mul_nonneg (hσ s) (sq_nonneg _))

/-- **one lot before the play is the most risky schedule**: if each person has the same chance in
each of the `K` choices, then the mean of a convex function of the sum is greatest for one lot.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `σ`: the chance of each schedule (implicit), with `hσ`: not negative
* `h`: for each schedule, who is helped in the first, second, … choice of the robot (implicit)
* `hK`: `0 < K`
* `K`: a number of choices (implicit), with `hK`: at least one
* `hw`: `∀ t < K, ∀ (j : I), chanceAt σ h t j = w j`
* `w`: the chance of each person in each choice (implicit), with `hw`
* `hσ`: `∀ (s : S), 0 ≤ σ s`
* `g`: what a choice brings if a person is helped
* `hφ`: `ConvexOn ℝ Set.univ φ`
* `φ`: a convex function (implicit)

The result is the inequality. -/
theorem convex_le_lot [Fintype S] [Fintype I] {σ : S → ℝ} {h : S → ℕ → I} {K : ℕ} (hK : 0 < K)
    {w : I → ℝ} (hw : ∀ t < K, ∀ j, chanceAt σ h t j = w j) (hσ : ∀ s, 0 ≤ σ s) (g : I → ℝ)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∑ s, σ s * φ (∑ t ∈ range K, g (h s t)) ≤ ∑ j, w j * φ (K * g j) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have h1 : ∀ s, φ (∑ t ∈ range K, g (h s t)) ≤
      ∑ t ∈ range K, (K : ℝ)⁻¹ * φ (K * g (h s t)) := by
    intro s
    have h2 := hφ.map_sum_le (t := range K) (w := fun _ => (K : ℝ)⁻¹)
      (p := fun t => (K : ℝ) * g (h s t)) (fun _ _ => by positivity)
      (by simp [hK']) fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul] at h2
    rwa [sum_congr rfl fun t _ => inv_mul_cancel_left₀ hK' (g (h s t))] at h2
  refine (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (hσ s)).trans (le_of_eq ?_)
  have h3 : ∀ t ∈ range K, ∑ s, σ s * ((K : ℝ)⁻¹ * φ (K * g (h s t))) =
      (K : ℝ)⁻¹ * ∑ j, w j * φ (K * g j) := fun t ht => by
    have h4 : ∑ j, w j * φ (K * g j) = ∑ s, σ s * φ (K * g (h s t)) := by
      rw [← chance_sum σ h t fun j => φ (K * g j)]
      exact sum_congr rfl fun j _ => by rw [hw t (mem_range.1 ht) j]
    rw [h4, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl h3, sum_const, card_range, nsmul_eq_mul,
    mul_inv_cancel_left₀ hK']

/-- if the same choice comes each time, then it brings the same each time.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each person
* `v`: for each person, how good each option is, in every choice the same
* `t`: which choice it is
* `j`: the person who is helped
* `i`: the person for whom the value is

The result is the equation. -/
theorem gain_same (α : I → ℝ) (v : I → Fin (n + 1) → ℝ) (t : ℕ) (j i : I) :
    gain α (fun i _ => v i) t j i = gain α (fun i _ => v i) 0 j i := rfl

/-- if the same choice comes each time, then the noise is the same each time.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each person
* `v`: for each person, how good each option is, in every choice the same
* `t`: which choice it is
* `j`: the person who is helped
* `i`: the person for whom the value is

The result is the equation. -/
theorem noise_same (α : I → ℝ) (v : I → Fin (n + 1) → ℝ) (t : ℕ) (j i : I) :
    noise α (fun i _ => v i) t j i = noise α (fun i _ => v i) 0 j i := rfl

/-- what person `i` gets on average with one lot before the play if the same choice comes `K` times.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `w`: the weight of each person (implicit)
* `v`: for each person, how good each option is, in every choice the same
* `K`: a number of choices
* `i`: a person

The result is the equation. -/
theorem lot_mean [Fintype I] (α : I → ℝ) {w : I → ℝ} (v : I → Fin (n + 1) → ℝ) (K : ℕ) (i : I) :
    lotOnce α w (total fun i _ => v i) (series n K []) (total (fun i _ => v i) i) =
      K * ∑ j, w j * gain α (fun i _ => v i) 0 j i := by
  classical
  rw [← turns_const, turns_mean]
  simp only [gain_same α v, chanceAt, sum_ite_eq', mem_univ, ite_true, sum_const, card_range,
    nsmul_eq_mul]

/-- the mean square distance from a number with one lot before the play if the same choice comes `K`
times.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `w`: the weight of each person (implicit)
* `v`: for each person, how good each option is, in every choice the same
* `K`: a number of choices
* `i`: a person
* `c`: the number

The result is the equation. -/
theorem lot_spread [Fintype I] (α : I → ℝ) {w : I → ℝ} (v : I → Fin (n + 1) → ℝ) (K : ℕ) (i : I)
    (c : ℝ) :
    lotOnce α w (total fun i _ => v i) (series n K [])
      (fun l => (total (fun i _ => v i) i l - c) ^ 2) =
      K * ∑ j, w j * noise α (fun i _ => v i) 0 j i +
        ∑ j, w j * (K * gain α (fun i _ => v i) 0 j i - c) ^ 2 := by
  classical
  rw [← turns_const, turns_spread]
  simp only [gain_same α v, noise_same α v, chanceAt, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_range, nsmul_eq_mul]

/-- **taking turns is never more risky than one lot before the play**: if the same choice comes `K`
times and each person has the same chance in each of them, then the means are the same, and the mean
square distance from any number is greatest for one lot.

* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `hσ`: `∀ (s : S), 0 ≤ σ s`
* `σ`: the chance of each schedule (implicit), with `hσ`: not negative
* `h`: for each schedule, who is helped in the first, second, … choice of the robot (implicit)
* `hK`: `0 < K`
* `K`: a number of choices (implicit), with `hK`: at least one
* `hw`: `∀ t < K, ∀ (j : I), chanceAt σ h t j = w j`
* `w`: the chance of each person in each choice (implicit), with `hw`
* `v`: for each person, how good each option is, in every choice the same
* `i`: a person
* `c`: the number

The result: the equation and the inequality. -/
theorem turns_spread_le [Fintype S] [Fintype I] (α : I → ℝ) {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    {h : S → ℕ → I} {K : ℕ} (hK : 0 < K) {w : I → ℝ}
    (hw : ∀ t < K, ∀ j, chanceAt σ h t j = w j) (v : I → Fin (n + 1) → ℝ) (i : I) (c : ℝ) :
    turns α σ h (total fun i _ => v i) (series n K []) (total (fun i _ => v i) i) =
        lotOnce α w (total fun i _ => v i) (series n K []) (total (fun i _ => v i) i) ∧
      turns α σ h (total fun i _ => v i) (series n K [])
          (fun l => (total (fun i _ => v i) i l - c) ^ 2) ≤
        lotOnce α w (total fun i _ => v i) (series n K [])
          (fun l => (total (fun i _ => v i) i l - c) ^ 2) := by
  have e : ∀ f : I → ℝ, ∑ t ∈ range K, ∑ j, chanceAt σ h t j * f j = K * ∑ j, w j * f j := by
    intro f
    rw [sum_congr rfl fun t ht => sum_congr rfl fun j _ => by rw [hw t (mem_range.1 ht) j],
      sum_const, card_range, nsmul_eq_mul]
  have hc : ConvexOn ℝ Set.univ fun x : ℝ => (x - c) ^ 2 := by
    have h1 := (even_two.convexOn_pow (𝕜 := ℝ)).translate_right (-c)
    simpa [Function.comp_def, sub_eq_neg_add] using h1
  constructor
  · rw [turns_mean, lot_mean]
    simp only [gain_same α v]
    exact e _
  · rw [turns_spread, lot_spread]
    simp only [gain_same α v, noise_same α v]
    rw [e]
    exact add_le_add_right (convex_le_lot hK hw hσ (fun j => gain α (fun i _ => v i) 0 j i) hc) _

/-- **strict turns of two persons**: the first one is helped in the choices 0, 2, 4, …, the other
one in between.

* `s`: who begins
* `t`: which choice it is

The result is a person. -/
def inTurn (s : Fin 2) (t : ℕ) : Fin 2 := if t % 2 = 0 then s else 1 - s

/-- if a coin decides who begins, then in each choice each of the two is helped with the chance one
half.

* `t`: which choice it is
* `j`: one of the two persons

The result is the equation. -/
theorem inTurn_chance (t : ℕ) (j : Fin 2) :
    chanceAt (fun _ : Fin 2 => (1 : ℝ) / 2) inTurn t j = 1 / 2 := by
  unfold chanceAt inTurn
  rw [Fin.sum_univ_two]
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> fin_cases j <;> simp [h]

/-- with strict turns, `2 m` choices bring `m` times the sum of the two gains, whoever begins.

* `g`: what a choice brings if a person is helped
* `s`: who begins
* `m`: half the number of choices

The result: the equation for each `m`. -/
theorem inTurn_sum (g : Fin 2 → ℝ) (s : Fin 2) :
    ∀ m : ℕ, ∑ t ∈ range (2 * m), g (inTurn s t) = m * (g 0 + g 1)
  | 0 => by simp
  | m + 1 => by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        inTurn_sum g s m]
      have h1 : inTurn s (2 * m) = s := by simp [inTurn]
      have h2 : inTurn s (2 * m + 1) = 1 - s := by simp [inTurn, Nat.add_mod]
      rw [h1, h2]
      push_cast
      fin_cases s <;> simp <;> ring

/-- **strict turns and one lot, two persons, the same choice `2 m` times**: the mean square distance
from the mean is `m` times the sum of the two noises for strict turns; for one lot by a coin `m² (g
0 - g 1)²` is added.

* `n`: one less than the number of options in each choice (implicit)
* `α`: the strength of the help for each of the two persons
* `v`: for each person, how good each option is, in every choice the same
* `i`: one of the two persons
* `m`: half the number of choices

The result: the two equations. -/
theorem inTurn_spread (α : Fin 2 → ℝ) (v : Fin 2 → Fin (n + 1) → ℝ) (i : Fin 2) (m : ℕ) :
    let g := fun j => gain α (fun i _ => v i) 0 j i
    let c := m * (g 0 + g 1)
    let dev := fun l => (total (fun i _ => v i) i l - c) ^ 2
    let σ : Fin 2 → ℝ := fun _ => 1 / 2
    turns α σ inTurn (total fun i _ => v i) (series n (2 * m) []) dev =
        m * (noise α (fun i _ => v i) 0 0 i + noise α (fun i _ => v i) 0 1 i) ∧
      lotOnce α σ (total fun i _ => v i) (series n (2 * m) []) dev =
        m * (noise α (fun i _ => v i) 0 0 i + noise α (fun i _ => v i) 0 1 i) +
          m ^ 2 * (g 0 - g 1) ^ 2 := by
  intro g c dev σ
  constructor
  · show turns α σ inTurn _ _ (fun l => (total (fun i _ => v i) i l - c) ^ 2) = _
    rw [turns_spread]
    simp only [gain_same α v, noise_same α v]
    have h1 : ∀ s, ∑ t ∈ range (2 * m), gain α (fun i _ => v i) 0 (inTurn s t) i = c := fun s =>
      inTurn_sum g s m
    simp only [h1, sub_self, σ, inTurn_chance, Fin.sum_univ_two, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    ring
  · show lotOnce α σ _ _ (fun l => (total (fun i _ => v i) i l - c) ^ 2) = _
    rw [lot_spread]
    simp only [Fin.sum_univ_two, σ, c, g]
    push_cast
    ring

end SafeAgents.Constrained.Course
