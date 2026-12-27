import Trial.Rules.PrincipalsTurnsSpread

/-!
# A lot that is drawn again now and then

Before the first choice the robot draws a person. Before each later choice it draws a new one with
probability `θ`, else it goes on helping the same. With `θ = 0` this is one lot before the play,
with `θ = 1` a new lot before each choice. It is a schedule by lot (`PrincipalsTurns.lean`): what is
drawn is the first person and, for each later choice, either nothing or a new person (`renewLaw`,
`renewed`).

In plays with `K + 1` choices, for a person with weight `w`:

* **`renew_sometime`**: the chance to be helped at least once, which is the greatest possible change
  by a report, is `1 - (1 - w)(1 - θ w)^K`;
* **`renew_always`**: the chance to be helped in every choice, which is the share that is
  guaranteed, is `w (1 - θ (1 - w))^K`;
* **`renew_say_full`**, **`renew_share_gone`**: however small `θ > 0` is, the first number tends to
  1 and the second to 0 as plays get longer;
* **`renew_chanceAt`**: in each single choice each person is helped with a chance equal to their
  weight.

Definitions: `redraw`, `renewLaw`, `renewed`.
-/

namespace SafeAgents.Constrained.Course

open Finset Filter
open scoped Topology

variable {Ω I : Type}

/-- the chances before a later choice: nothing is drawn with probability `1 - θ`, and person `i` is
drawn with probability `θ` times their weight.

* `I`: the persons (implicit)
* `θ`: the chance that the lot is drawn again before a choice
* `w`: the weight of each person

The result: the probability of drawing nothing or a person. -/
noncomputable def redraw (θ : ℝ) (w : I → ℝ) : Option I → ℝ
  | none => 1 - θ
  | some i => θ * w i

/-- the chance of a whole list of draws: the first person, and for each of the `K` later choices
nothing or a new person, all drawn independently.

* `I`: the persons (implicit)
* `θ`: the chance that the lot is drawn again before a choice
* `w`: the weight of each person
* `K`: how many choices there are after the first one

The result: a number for each list of draws. -/
noncomputable def renewLaw (θ : ℝ) (w : I → ℝ) (K : ℕ) : I × (Fin K → Option I) → ℝ :=
  fun s => w s.1 * ∏ t, redraw θ w (s.2 t)

/-- **who is helped in each choice**: the person who was drawn last.

* `I`: the persons (implicit)
* `K`: how many choices there are after the first one
* `s`: the first person and the later draws

The result: the person for the first, second, … choice. -/
def renewed (K : ℕ) (s : I × (Fin K → Option I)) : ℕ → I
  | 0 => s.1
  | t + 1 => if ht : t < K then (s.2 ⟨t, ht⟩).getD (renewed K s t) else renewed K s t

/-- the chances before a later choice add up to 1.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `h1`: `∑ i, w i = 1`
* `θ`: the chance that the lot is drawn again before a choice (implicit)
* `w`: the weight of each person (implicit), with `h1`: they add up to 1

The result is the equation. -/
theorem redraw_sum [Fintype I] {θ : ℝ} {w : I → ℝ} (h1 : ∑ i, w i = 1) :
    ∑ o, redraw θ w o = 1 := by
  rw [Fintype.sum_option]
  simp only [redraw]
  rw [← mul_sum, h1]
  ring

/-- the chances before a later choice are not negative.

* `I`: the persons (implicit)
* `h0`: `0 ≤ θ`
* `h1`: `θ ≤ 1`
* `θ`: the chance that the lot is drawn again before a choice (implicit), with `h0` and `h1`:
  between 0 and 1
* `hw`: `∀ (i : I), 0 ≤ w i`
* `w`: the weight of each person (implicit), with `hw`: not negative
* `o`: nothing or a person

The result: this holds for nothing and for each person. -/
theorem redraw_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ o, 0 ≤ redraw θ w o
  | none => sub_nonneg.2 h1
  | some i => mul_nonneg h0 (hw i)

/-- the chance that the first person is in `A` and that all later draws are in `B`.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `θ`: the chance that the lot is drawn again before a choice
* `w`: the weight of each person
* `K`: how many choices there are after the first one
* `A`: a set of persons
* `B`: a set of possible draws

The result: it is the product of the single chances. -/
theorem renew_sum [Fintype I] [DecidableEq I] (θ : ℝ) (w : I → ℝ) (K : ℕ) (A : Finset I)
    (B : Finset (Option I)) :
    ∑ s : I × (Fin K → Option I),
      (if s.1 ∈ A ∧ ∀ t, s.2 t ∈ B then renewLaw θ w K s else 0) =
      (∑ i ∈ A, w i) * (∑ o ∈ B, redraw θ w o) ^ K := by
  have h1 : (∑ o ∈ B, redraw θ w o) ^ K =
      ∑ r ∈ Fintype.piFinset fun _ : Fin K => B, ∏ t, redraw θ w (r t) := by
    rw [sum_prod_piFinset B fun (_ : Fin K) o => redraw θ w o]
    simp
  rw [h1, sum_mul_sum, ← sum_product', ← sum_filter]
  refine sum_congr ?_ fun s _ => rfl
  ext s
  simp [Fintype.mem_piFinset]

/-- the chances of the lists of draws are a law.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `h0`: `0 ≤ θ`
* `h1`: `θ ≤ 1`
* `θ`: the chance that the lot is drawn again before a choice (implicit), with `h0` and `h1`:
  between 0 and 1
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law
* `K`: how many choices there are after the first one

The result is a proposition that holds. -/
theorem renewLaw_isLaw [Fintype I] {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {w : I → ℝ}
    (hw : IsLaw w) (K : ℕ) : IsLaw (renewLaw θ w K) := by
  classical
  refine ⟨fun s => mul_nonneg (hw.1 _) (prod_nonneg fun t _ => redraw_nonneg h0 h1 hw.1 _), ?_⟩
  have h2 := renew_sum θ w K univ univ
  rw [hw.2, redraw_sum hw.2, one_pow, one_mul] at h2
  rw [← h2]
  exact sum_congr rfl fun s _ => by simp

/-- person `i` is helped in every choice exactly if this person is drawn first and later nothing
else is drawn.

* `I`: the persons (implicit)
* `K`: how many choices there are after the first one (implicit)
* `s`: the first person and the later draws
* `i`: a person

The result is the equivalence. -/
theorem renewed_always {K : ℕ} (s : I × (Fin K → Option I)) (i : I) :
    (∀ t < K + 1, renewed K s t = i) ↔ s.1 = i ∧ ∀ t, s.2 t = none ∨ s.2 t = some i := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos _), fun t => ?_⟩
    have h1 := h (t + 1) (Nat.succ_lt_succ t.2)
    rw [renewed, dite_eq_left t.2] at h1
    cases h2 : s.2 t with
    | none => exact Or.inl rfl
    | some j =>
      have h3 : s.2 ⟨t, t.2⟩ = some j := h2
      rw [h3] at h1
      exact Or.inr (congrArg some h1)
  · rintro ⟨h0, h⟩ t
    induction t with
    | zero => exact fun _ => h0
    | succ t ih =>
      intro ht
      have h1 := Nat.lt_of_succ_lt_succ ht
      rw [renewed, dite_eq_left h1]
      rcases h ⟨t, h1⟩ with h2 | h2
      · rw [h2]
        exact ih (by omega)
      · rw [h2]
        rfl

/-- person `i` is never helped exactly if this person is never drawn.

* `I`: the persons (implicit)
* `K`: how many choices there are after the first one (implicit)
* `s`: the first person and the later draws
* `i`: a person

The result is the equivalence. -/
theorem renewed_never {K : ℕ} (s : I × (Fin K → Option I)) (i : I) :
    (∀ t < K + 1, renewed K s t ≠ i) ↔ s.1 ≠ i ∧ ∀ t, s.2 t ≠ some i := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos _), fun t h2 => ?_⟩
    have h1 := h (t + 1) (Nat.succ_lt_succ t.2)
    have h3 : s.2 ⟨t, t.2⟩ = some i := h2
    rw [renewed, dite_eq_left t.2, h3] at h1
    exact h1 rfl
  · rintro ⟨h0, h⟩ t
    induction t with
    | zero => exact fun _ => h0
    | succ t ih =>
      intro ht
      have h1 := Nat.lt_of_succ_lt_succ ht
      rw [renewed, dite_eq_left h1]
      cases h2 : s.2 ⟨t, h1⟩ with
      | none => exact ih (by omega)
      | some j => exact fun h3 => h ⟨t, h1⟩ (h2.trans (congrArg some h3))

/-- **the share that is left if the lot is drawn again now and then**: the chance to be helped in
every choice.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `θ`: the chance that the lot is drawn again before a choice (implicit)
* `w`: the weight of each person (implicit)
* `K`: how many choices there are after the first one
* `i`: a person

The result: the chance is `w (1 - θ (1 - w))^K`. -/
theorem renew_always [Fintype I] {θ : ℝ} {w : I → ℝ} (K : ℕ) (i : I) :
    always (renewLaw θ w K) (renewed K) (K + 1) i = w i * (1 - θ * (1 - w i)) ^ K := by
  classical
  have h1 := renew_sum θ w K {i} {none, some i}
  rw [sum_singleton, sum_pair (Option.some_ne_none i).symm] at h1
  rw [show 1 - θ * (1 - w i) = redraw θ w none + redraw θ w (some i) by simp only [redraw]; ring,
    ← h1, always]
  refine sum_congr rfl fun s _ => ?_
  simp only [renewed_always, mem_singleton, mem_insert]

/-- **the say if the lot is drawn again now and then**: the chance to be helped at least once.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `h0`: `0 ≤ θ`
* `h1`: `θ ≤ 1`
* `θ`: the chance that the lot is drawn again before a choice (implicit), with `h0` and `h1`:
  between 0 and 1
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law
* `K`: how many choices there are after the first one
* `i`: a person

The result: the chance is `1 - (1 - w)(1 - θ w)^K`. -/
theorem renew_sometime [Fintype I] {θ : ℝ} {w : I → ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hw : IsLaw w) (K : ℕ) (i : I) :
    sometime (renewLaw θ w K) (renewed K) (K + 1) i =
      1 - (1 - w i) * (1 - θ * w i) ^ K := by
  classical
  have h2 := renew_sum θ w K (univ.erase i) (univ.erase (some i))
  have h3 := sum_erase_eq_sub (f := w) (mem_univ i)
  have h4 := sum_erase_eq_sub (f := redraw θ w) (mem_univ (some i))
  rw [hw.2] at h3
  rw [redraw_sum hw.2] at h4
  rw [h3, h4] at h2
  rw [show θ * w i = redraw θ w (some i) from rfl, ← h2, ← (renewLaw_isLaw h0 h1 hw K).2,
    ← sum_sub_distrib, sometime]
  refine sum_congr rfl fun s _ => ?_
  have h5 : (s.1 ∈ univ.erase i ∧ ∀ t, s.2 t ∈ univ.erase (some i)) ↔
      ¬ ∃ t < K + 1, renewed K s t = i := by
    have h6 := renewed_never s i
    constructor
    · rintro h ⟨t, ht, e⟩
      exact h6.2 (by simpa using h) t ht e
    · intro h
      simpa using h6.1 fun t ht e => h ⟨t, ht, e⟩
  by_cases h6 : ∃ t < K + 1, renewed K s t = i
  · rw [ite_eq_left h6, ite_eq_right fun h => h5.1 h h6, sub_zero]
  · rw [ite_eq_right h6, ite_eq_left (h5.2 h6), sub_self]

/-- a further draw does not change who is helped before it.

* `I`: the persons (implicit)
* `K`: how many choices there are after the first one (implicit)
* `j`: the first person
* `r`: the later draws
* `o`: one more draw
* `t`: which choice it is, at most `K`

The result: the equation for each choice before the last one. -/
theorem renewed_shorter {K : ℕ} (j : I) (r : Fin K → Option I) (o : Option I) :
    ∀ t ≤ K, renewed (K + 1) (j, Fin.snoc r o) t = renewed K (j, r) t
  | 0, _ => rfl
  | t + 1, ht => by
      have h1 : t < K := ht
      have h2 : (Fin.snoc r o : Fin (K + 1) → Option I) ⟨t, by omega⟩ = r ⟨t, h1⟩ :=
        Fin.snoc_castSucc (α := fun _ => Option I) o r ⟨t, h1⟩
      rw [renewed, renewed, dite_eq_left h1, dite_eq_left (by omega : t < K + 1),
        renewed_shorter j r o t (by omega)]
      exact congrArg (Option.getD · _) h2

/-- who is helped in the last choice: the person who is drawn before it or, if nothing is drawn, the
one before.

* `I`: the persons (implicit)
* `K`: how many choices there are after the first one (implicit)
* `j`: the first person
* `r`: the later draws
* `o`: the last draw

The result is the equation. -/
theorem renewed_last {K : ℕ} (j : I) (r : Fin K → Option I) (o : Option I) :
    renewed (K + 1) (j, Fin.snoc r o) (K + 1) = o.getD (renewed K (j, r) K) := by
  rw [renewed, dite_eq_left (Nat.lt_succ_self K), renewed_shorter j r o K le_rfl]
  exact congrArg (Option.getD · _) (Fin.snoc_last (α := fun _ => Option I) o r)

/-- a mean over the lists with one more draw is a mean over the shorter lists and the last draw.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `θ`: the chance that the lot is drawn again before a choice
* `w`: the weight of each person
* `K`: how many choices there are after the first one
* `F`: a number for each longer list

The result is the equation. -/
theorem renew_split [Fintype I] (θ : ℝ) (w : I → ℝ) (K : ℕ)
    (F : I × (Fin (K + 1) → Option I) → ℝ) :
    ∑ s, renewLaw θ w (K + 1) s * F s =
      ∑ s : I × (Fin K → Option I), renewLaw θ w K s *
        ∑ o, redraw θ w o * F (s.1, Fin.snoc s.2 o) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [← (Fin.snocEquiv fun _ : Fin (K + 1) => Option I).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun o _ => ?_
  have h1 : ∏ t, redraw θ w ((Fin.snoc r o : Fin (K + 1) → Option I) t) =
      (∏ t, redraw θ w (r t)) * redraw θ w o := by
    rw [Fin.prod_univ_castSucc]
    simp
  show w j * (∏ t, redraw θ w ((Fin.snoc r o : Fin (K + 1) → Option I) t)) *
    F (j, Fin.snoc r o) = w j * (∏ t, redraw θ w (r t)) * _
  rw [h1]
  ring

/-- **in each single choice each person is helped with a chance equal to their weight.**

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `h1`: `∑ i, w i = 1`
* `θ`: the chance that the lot is drawn again before a choice (implicit)
* `w`: the weight of each person (implicit), with `h1`: they add up to 1
* `j`: a person
* `K`: how many choices there are after the first one
* `t`: which choice it is, at most `K`

The result: the equation for each number of later choices and each choice. -/
theorem renew_chanceAt [Fintype I] {θ : ℝ} {w : I → ℝ} (h1 : ∑ i, w i = 1) (j : I) :
    ∀ (K t : ℕ), t ≤ K → chanceAt (renewLaw θ w K) (renewed K) t j = w j := by
  classical
  have e : ∀ K t, chanceAt (renewLaw θ w K) (renewed K) t j =
      ∑ s, renewLaw θ w K s * if renewed K s t = j then 1 else 0 := fun K t => by
    rw [chanceAt]
    exact sum_congr rfl fun s _ => by split_ifs <;> simp
  intro K
  induction K with
  | zero =>
    intro t ht
    obtain rfl : t = 0 := by omega
    rw [e, Fintype.sum_prod_type]
    simp only [renewLaw, renewed, univ_eq_empty, prod_empty, mul_one, univ_unique, sum_singleton]
    refine (sum_eq_single j (fun i _ hi => ?_) fun h => absurd (mem_univ j) h).trans ?_
    · exact (congrArg (w i * ·) (ite_eq_right hi)).trans (mul_zero _)
    · exact (congrArg (w j * ·) (ite_eq_left rfl)).trans (mul_one _)
  | succ K ih =>
    intro t ht
    rw [e, renew_split]
    rcases Nat.lt_or_eq_of_le ht with h2 | rfl
    · have h3 : t ≤ K := by omega
      rw [← ih t h3, e]
      refine sum_congr rfl fun s _ => ?_
      simp only [renewed_shorter s.1 s.2 _ t h3, ← sum_mul, redraw_sum h1, one_mul]
    · simp only [renewed_last, Fintype.sum_option, Option.getD, redraw, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ite_true]
      have h3 := ih K le_rfl
      rw [e] at h3
      have h4 : ∀ s, renewLaw θ w K s * ((if renewed K s K = j then 1 - θ else 0) + θ * w j) =
          (1 - θ) * (renewLaw θ w K s * if renewed K s K = j then 1 else 0) +
            θ * w j * renewLaw θ w K s := fun s => by
        split_ifs <;> ring
      have h5 : ∑ s, renewLaw θ w K s = 1 := by
        have h6 := renew_sum θ w K univ univ
        rw [h1, redraw_sum h1, one_pow, one_mul] at h6
        rw [← h6]
        exact sum_congr rfl fun s _ => by simp
      refine (sum_congr rfl fun s _ => h4 s).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h3, h5]
      ring

/-- **in long plays each person has the full say**, however rarely the lot is drawn again.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `h0`: `0 < θ`
* `h1`: `θ ≤ 1`
* `θ`: the chance that the lot is drawn again before a choice (implicit), with `h0` and `h1`:
  positive and at most 1
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law
* `hi`: `0 < w i`
* `i`: a person (implicit), with `hi`: with a positive weight

The result: the chance to be helped at least once tends to 1. -/
theorem renew_say_full [Fintype I] {θ : ℝ} {w : I → ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hw : IsLaw w) {i : I} (hi : 0 < w i) :
    Tendsto (fun K => sometime (renewLaw θ w K) (renewed K) (K + 1) i) atTop (𝓝 1) := by
  have h2 : w i ≤ 1 := hw.2 ▸ single_le_sum (fun j _ => hw.1 j) (mem_univ i)
  have h3 : Tendsto (fun K => (1 - θ * w i) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith) (by nlinarith [mul_pos h0 hi])
  have h4 := (h3.const_mul (1 - w i)).const_sub 1
  rw [mul_zero, sub_zero] at h4
  exact h4.congr fun K => (renew_sometime h0.le h1 hw K i).symm

/-- **in long plays nobody has a share that is guaranteed**, however rarely the lot is drawn again.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `h0`: `0 < θ`
* `h1`: `θ ≤ 1`
* `θ`: the chance that the lot is drawn again before a choice (implicit), with `h0` and `h1`:
  positive and at most 1
* `hw`: `∀ (i : I), 0 ≤ w i`
* `w`: the weight of each person (implicit), with `hw`: not negative
* `hi`: `w i < 1`
* `i`: a person (implicit), with `hi`: whose weight is not all

The result: the chance to be helped in every choice tends to 0. -/
theorem renew_share_gone [Fintype I] {θ : ℝ} {w : I → ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hw : ∀ i, 0 ≤ w i) {i : I} (hi : w i < 1) :
    Tendsto (fun K => always (renewLaw θ w K) (renewed K) (K + 1) i) atTop (𝓝 0) := by
  have h3 : Tendsto (fun K => (1 - θ * (1 - w i)) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith [hw i])
      (by nlinarith [mul_pos h0 (sub_pos.2 hi)])
  have h4 := h3.const_mul (w i)
  rw [mul_zero] at h4
  exact h4.congr fun K => (renew_always K i).symm

end SafeAgents.Constrained.Course
