import Trial.Rules.PrincipalsTurns

/-!
# A list drawn before the play, or a next person drawn after each choice: the same rules

`PrincipalsTurns.lean` describes a robot that helps in turns: a list, drawn by lot before the play,
says whom the robot helps in each of its choices (`turns`). One can also describe such a robot step
by step. Whenever a choice comes, it draws the person whom it helps, and the chances may depend on
whom it has helped so far (`follow`).

This file shows that both descriptions give the same rules.

* **`follow_eq_turns`**: a robot that draws the next person step by step is one with a list drawn
  before the play. The chance of a list is the product of the chances of its entries (`rowChance`).
* **`turns_eq_follow`**: a robot with a list drawn before the play is one that draws step by step.
  The chances of the next person are those of the lists that begin as the play has begun (`nextBy`).

So a theorem about all lists drawn before the play also holds for all robots that draw the next
person from those helped so far. The chances must not depend on anything else, such as what has
happened in the play.
-/

namespace SafeAgents.Constrained.Course

open Finset

variable {Ω I S : Type}

/-- **Help by step-by-step draws**: in each choice of the robot the next person is drawn, with
chances that depend on whom the robot has helped so far. Then the robot helps this person softly, as
in `tour`.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `α`: how strongly the robot helps each person
* `x`: how good each end is for each person
* `r`: the chances of the next person, after each list of those helped so far, the newest one first

The result: for each play, each list of those helped before and each number `u` for the ends, the
mean of `u` over the ends. -/
noncomputable def follow [Fintype I] (α : I → ℝ) (x : I → Ω → ℝ) (r : List I → I → ℝ) :
    Course Ω → List I → (Ω → ℝ) → ℝ
  | done ω, _, u => u ω
  | robot _ next, l, u => ∑ i, r l i * ∑ k,
      soft (α i) (fun j => alone (α i) (x i) (next j) (x i)) k * follow α x r (next k) (i :: l) u
  | chance _ p next, l, u => ∑ k, p k * follow α x r (next k) l u

/-- **The chance that the next persons are those of a list**: the product of the chances of its
entries.

* `I`: the persons (implicit)
* `r`: the chances of the next person, after each list of those helped so far

The result: for the list of those helped so far, a length and a list of this length, its chance. -/
def rowChance (r : List I → I → ℝ) : List I → (n : ℕ) → (Fin n → I) → ℝ
  | _, 0, _ => 1
  | l, n + 1, f => r l (f 0) * rowChance r (f 0 :: l) n fun t => f t.succ

/-- a finite list, made endless with one person.

* `I`: the persons (implicit)
* `d`: the person after the end of the list
* `n`: the length of the list (implicit)
* `f`: the list
* `t`: the place

The result is the person at this place. -/
def extend (d : I) {n : ℕ} (f : Fin n → I) (t : ℕ) : I := if ht : t < n then f ⟨t, ht⟩ else d

/-- a sum over the lists with one more entry is a sum over the first entry and the rest.

* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `n`: the length of the rest (implicit)
* `F`: the number for each list

The result is the equation. -/
theorem sum_rows [Fintype I] {n : ℕ} (F : (Fin (n + 1) → I) → ℝ) :
    ∑ f, F f = ∑ i, ∑ g : Fin n → I, F (Fin.cons i g) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (n + 1) => I).sum_comp]
  rfl

/-- the chances of all lists of one length are a probability law.

* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `r`, `hr`: the chances of the next person, after each list of those helped so far; each of them a
  probability law
* `n`: the length of the list
* `l`: those helped so far, the newest one first

The result is that law. -/
theorem rowChance_law [Fintype I] {r : List I → I → ℝ} (hr : ∀ l, IsLaw (r l)) :
    ∀ (n : ℕ) (l : List I), IsLaw (rowChance r l n)
  | 0, l => ⟨fun _ => zero_le_one, by simp [rowChance]⟩
  | n + 1, l => by
    refine ⟨fun f => mul_nonneg ((hr l).1 _) ((rowChance_law hr n _).1 _), ?_⟩
    rw [sum_rows]
    have h : ∀ i, ∑ g : Fin n → I, rowChance r l (n + 1) (Fin.cons i g) = r l i := fun i => by
      have h1 : ∀ g : Fin n → I, rowChance r l (n + 1) (Fin.cons i g) =
          r l i * rowChance r (i :: l) n g := fun _ => rfl
      simp only [h1]
      rw [← mul_sum, (rowChance_law hr n (i :: l)).2, mul_one]
    simp only [h]
    exact (hr l).2

/-- the first person of an extended list.

* `I`: the persons (implicit)
* `d`: the person after the end of the list
* `n`: the length of the rest (implicit)
* `i`: the first person
* `g`: the rest of the list

The result is the equation. -/
theorem extend_zero (d : I) {n : ℕ} (i : I) (g : Fin n → I) :
    extend d (Fin.cons i g : Fin (n + 1) → I) 0 = i := by
  simp only [extend, Nat.succ_pos, dite_true]
  rfl

/-- the later persons of an extended list.

* `I`: the persons (implicit)
* `d`: the person after the end of the list
* `n`: the length of the rest (implicit)
* `i`: the first person
* `g`: the rest of the list
* `t`: the place in the rest

The result is the equation. -/
theorem extend_succ (d : I) {n : ℕ} (i : I) (g : Fin n → I) (t : ℕ) :
    extend d (Fin.cons i g : Fin (n + 1) → I) (t + 1) = extend d g t := by
  unfold extend
  by_cases h : t < n
  · rw [dite_eq_left (Nat.succ_lt_succ h), dite_eq_left h]
    rfl
  · rw [dite_eq_right (fun h1 => h (Nat.lt_of_succ_lt_succ h1)), dite_eq_right h]

/-- Step-by-step draws are a mean over lists, from any point of the play on.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `α`: how strongly the robot helps each person
* `x`: how good each end is for each person
* `r`, `hr`: the chances of the next person, after each list of those helped so far; each of them a
  probability law
* `d`: a person who fills up a list at its end
* `T`: the play
* `K`: a number of choices that the play does not exceed

The result is the equation, for each list of those helped before and each number for the ends. -/
theorem follow_eq_rows [Fintype I] (α : I → ℝ) (x : I → Ω → ℝ) {r : List I → I → ℝ}
    (hr : ∀ l, IsLaw (r l)) (d : I) : ∀ (T : Course Ω) (K : ℕ), choices T ≤ K →
      ∀ (l : List I) (u : Ω → ℝ), follow α x r T l u =
        ∑ f : Fin K → I, rowChance r l K f * tour α x T (extend d f) u
  | done ω, K, _, l, u => by
    show u ω = ∑ f : Fin K → I, rowChance r l K f * u ω
    rw [← sum_mul, (rowChance_law hr K l).2, one_mul]
  | robot n next, 0, hK, _, _ => absurd hK (Nat.not_succ_le_zero _)
  | robot n next, K + 1, hK, l, u => by
    have hk : ∀ k, choices (next k) ≤ K := fun k =>
      (le_sup (f := fun k => choices (next k)) (mem_univ k)).trans (Nat.le_of_succ_le_succ hK)
    rw [sum_rows]
    refine sum_congr rfl fun i _ => ?_
    have h1 : ∀ g : Fin K → I, rowChance r l (K + 1) (Fin.cons i g) *
        tour α x (robot n next) (extend d (Fin.cons i g : Fin (K + 1) → I)) u =
          ∑ k, r l i * (soft (α i) (fun j => alone (α i) (x i) (next j) (x i)) k *
            (rowChance r (i :: l) K g * tour α x (next k) (extend d g) u)) := fun g => by
      have h2 : rowChance r l (K + 1) (Fin.cons i g) = r l i * rowChance r (i :: l) K g := rfl
      have h3 : tour α x (robot n next) (extend d (Fin.cons i g : Fin (K + 1) → I)) u =
          ∑ k, soft (α i) (fun j => alone (α i) (x i) (next j) (x i)) k *
            tour α x (next k) (extend d g) u := by
        simp only [tour, extend_zero, extend_succ]
      rw [h2, h3, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    simp only [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [follow_eq_rows α x hr d (next k) K (hk k) (i :: l) u, mul_sum, mul_sum]
  | chance n p next, K, hK, l, u => by
    have hk : ∀ k, choices (next k) ≤ K := fun k =>
      (le_sup (f := fun k => choices (next k)) (mem_univ k)).trans hK
    show ∑ k, p k * follow α x r (next k) l u =
      ∑ f : Fin K → I, rowChance r l K f * ∑ k, p k * tour α x (next k) (extend d f) u
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [follow_eq_rows α x hr d (next k) K (hk k) l u, mul_sum]
    exact sum_congr rfl fun f _ => by ring

/-- **Whoever draws the next person step by step could have drawn a whole list before the play.**

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `α`: how strongly the robot helps each person
* `x`: how good each end is for each person
* `r`, `hr`: the chances of the next person, after each list of those helped so far; each of them a
  probability law
* `d`: a person who fills up a list at its end
* `T`: the play (implicit)
* `K`, `hK`: a number of choices that the play does not exceed
* `u`: a number for each end

The result is the equation of the two means. -/
theorem follow_eq_turns [Fintype I] (α : I → ℝ) (x : I → Ω → ℝ) {r : List I → I → ℝ}
    (hr : ∀ l, IsLaw (r l)) (d : I) {T : Course Ω} {K : ℕ} (hK : choices T ≤ K) (u : Ω → ℝ) :
    follow α x r T [] u = turns α (rowChance r [] K) (fun f => extend d f) x T u :=
  follow_eq_rows α x hr d T K hK [] u

/-- the first persons of an endless list, the newest one first.

* `I`: the persons (implicit)
* `h`: the list

The result is a finite list for each length. -/
def past (h : ℕ → I) : ℕ → List I
  | 0 => []
  | n + 1 => h n :: past h n

open Classical in
/-- the chance of all the lists that begin as the play has begun.

* `I`: the persons (implicit)
* `S`: the lists that may be drawn (implicit)
* `[Fintype S]`: there are finitely many lists
* `σ`: the chance of each list
* `h`: for each list the person whom the robot helps in each choice
* `l`: those helped so far, the newest one first

The result is a number. -/
noncomputable def partOf [Fintype S] (σ : S → ℝ) (h : S → ℕ → I) (l : List I) : ℝ :=
  ∑ s, if past (h s) l.length = l then σ s else 0

open Classical in
/-- **The chances of the next person if a list was drawn before the play**: among the lists that
begin as the play has begun, the share of those that go on with this person. If there are none, the
person `d` is taken.

* `I`: the persons (implicit)
* `S`: the lists that may be drawn (implicit)
* `[Fintype S]`: there are finitely many lists
* `d`: the person who is taken if no list begins like this
* `σ`: the chance of each list
* `h`: for each list the person whom the robot helps in each choice
* `l`: those helped so far, the newest one first
* `i`: the next person

The result is a chance. -/
noncomputable def nextBy [Fintype S] (d : I) (σ : S → ℝ) (h : S → ℕ → I) (l : List I) (i : I) :
    ℝ :=
  if partOf σ h l = 0 then (if i = d then 1 else 0) else partOf σ h (i :: l) / partOf σ h l

open Classical in
/-- a list that begins with some persons has exactly one next person.

* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `h`: the list
* `l`: those helped so far, the newest one first
* `c`: a number
* `F`: a number for each person

The result is the equation. -/
theorem past_cons [Fintype I] (h : ℕ → I) (l : List I) (c : ℝ) (F : I → ℝ) :
    (if past h l.length = l then c else 0) * F (h l.length) =
      ∑ i, (if past h (i :: l).length = i :: l then c else 0) * F i := by
  have e : ∀ i, past h (i :: l).length = i :: l ↔ i = h l.length ∧ past h l.length = l :=
      fun i => by
    show h l.length :: past h l.length = i :: l ↔ _
    rw [List.cons.injEq, eq_comm]
  rw [sum_eq_single (h l.length)]
  · simp only [e, true_and]
  · intro i _ hi
    rw [ite_eq_right (fun h1 => hi ((e i).1 h1).1), zero_mul]
  · exact fun h1 => absurd (mem_univ _) h1

/-- the chances of the lists with one more entry add up.

* `I`: the persons (implicit)
* `S`: the lists that may be drawn (implicit)
* `[Fintype I]`: there are finitely many persons
* `[Fintype S]`: there are finitely many lists
* `σ`: the chance of each list
* `h`: for each list the person whom the robot helps in each choice
* `l`: those helped so far, the newest one first

The result is the equation. -/
theorem partOf_sum [Fintype I] [Fintype S] (σ : S → ℝ) (h : S → ℕ → I) (l : List I) :
    ∑ i, partOf σ h (i :: l) = partOf σ h l := by
  unfold partOf
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have := past_cons (h s) l (σ s) fun _ => 1
  simp only [mul_one] at this
  exact this.symm

/-- these chances are not negative.

* `I`: the persons (implicit)
* `S`: the lists that may be drawn (implicit)
* `[Fintype S]`: there are finitely many lists
* `σ`, `hσ`: the chance of each list, not negative
* `h`: for each list the person whom the robot helps in each choice
* `l`: those helped so far, the newest one first

The result is the inequality. -/
theorem partOf_nonneg [Fintype S] {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s) (h : S → ℕ → I) (l : List I) :
    0 ≤ partOf σ h l :=
  sum_nonneg fun s _ => by split_ifs; exacts [hσ s, le_rfl]

/-- the chances of the next person are a probability law.

* `I`: the persons (implicit)
* `S`: the lists that may be drawn (implicit)
* `[Fintype I]`: there are finitely many persons
* `[Fintype S]`: there are finitely many lists
* `d`: the person who is taken if no list begins like this
* `σ`, `hσ`: the chance of each list, not negative
* `h`: for each list the person whom the robot helps in each choice
* `l`: those helped so far, the newest one first

The result is that law. -/
theorem nextBy_law [Fintype I] [Fintype S] (d : I) {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    (h : S → ℕ → I) (l : List I) : IsLaw (nextBy d σ h l) := by
  classical
  by_cases h0 : partOf σ h l = 0
  · refine ⟨fun i => ?_, ?_⟩
    · rw [nextBy, ite_eq_left h0]
      split_ifs <;> norm_num
    · simp only [nextBy, ite_eq_left h0, sum_ite_eq', mem_univ, ite_true]
  · refine ⟨fun i => ?_, ?_⟩
    · rw [nextBy, ite_eq_right h0]
      exact div_nonneg (partOf_nonneg hσ h _) (partOf_nonneg hσ h _)
    · simp only [nextBy, ite_eq_right h0]
      rw [← sum_div, partOf_sum, div_self h0]

/-- the chance to begin like this times the chance of the next person.

* `I`: the persons (implicit)
* `S`: the lists that may be drawn (implicit)
* `[Fintype I]`: there are finitely many persons
* `[Fintype S]`: there are finitely many lists
* `d`: the person who is taken if no list begins like this
* `σ`, `hσ`: the chance of each list, not negative
* `h`: for each list the person whom the robot helps in each choice
* `l`: those helped so far, the newest one first
* `i`: the next person

The result is the equation. -/
theorem partOf_next [Fintype I] [Fintype S] (d : I) {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    (h : S → ℕ → I) (l : List I) (i : I) :
    partOf σ h l * nextBy d σ h l i = partOf σ h (i :: l) := by
  by_cases h0 : partOf σ h l = 0
  · have h1 : partOf σ h (i :: l) ≤ partOf σ h l := by
      rw [← partOf_sum σ h l]
      exact single_le_sum (f := fun i => partOf σ h (i :: l))
        (fun j _ => partOf_nonneg hσ h (j :: l)) (mem_univ i)
    rw [h0, zero_mul]
    exact le_antisymm (partOf_nonneg hσ h _) (h1.trans_eq h0)
  · rw [nextBy, ite_eq_right h0, mul_div_cancel₀ _ h0]

open Classical in
/-- Both descriptions agree from any point of the play on: the mean of the step-by-step draws, times
the chance of the lists that begin like this, is the mean over these lists.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the lists that may be drawn (implicit)
* `[Fintype I]`: there are finitely many persons
* `[Fintype S]`: there are finitely many lists
* `α`: how strongly the robot helps each person
* `x`: how good each end is for each person
* `d`: the person who is taken if no list begins like this
* `σ`, `hσ`: the chance of each list, not negative
* `h`: for each list the person whom the robot helps in each choice
* `T`: the play
* `l`: those helped so far, the newest one first
* `u`: a number for each end

The result is the equation. -/
theorem follow_part [Fintype I] [Fintype S] (α : I → ℝ) (x : I → Ω → ℝ) (d : I) {σ : S → ℝ}
    (hσ : ∀ s, 0 ≤ σ s) (h : S → ℕ → I) : ∀ (T : Course Ω) (l : List I) (u : Ω → ℝ),
      partOf σ h l * follow α x (nextBy d σ h) T l u =
        ∑ s, (if past (h s) l.length = l then σ s else 0) *
          tour α x T (fun t => h s (l.length + t)) u
  | done ω, l, u => by
    show _ * u ω = ∑ s, _ * u ω
    rw [← sum_mul, partOf]
  | robot n next, l, u => by
    have h1 : ∀ s, (if past (h s) l.length = l then σ s else 0) *
        tour α x (robot n next) (fun t => h s (l.length + t)) u =
          ∑ i, ∑ k, soft (α i) (fun j => alone (α i) (x i) (next j) (x i)) k *
            ((if past (h s) (i :: l).length = i :: l then σ s else 0) *
              tour α x (next k) (fun t => h s ((i :: l).length + t)) u) := fun s => by
      have h2 := past_cons (h s) l (σ s) fun i =>
        ∑ k, soft (α i) (fun j => alone (α i) (x i) (next j) (x i)) k *
          tour α x (next k) (fun t => h s (l.length + (t + 1))) u
      refine h2.trans (sum_congr rfl fun i _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have h3 : (fun t => h s (l.length + (t + 1))) = fun t => h s ((i :: l).length + t) :=
        funext fun t => by rw [List.length_cons]; congr 1; omega
      rw [h3]
      ring
    simp only [h1]
    show partOf σ h l * ∑ i, nextBy d σ h l i * _ = _
    rw [mul_sum, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, partOf_next d hσ, mul_sum, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, ← follow_part α x d hσ h (next k) (i :: l) u]
    ring
  | chance n p next, l, u => by
    show partOf σ h l * ∑ k, p k * follow α x (nextBy d σ h) (next k) l u =
      ∑ s, _ * ∑ k, p k * tour α x (next k) (fun t => h s (l.length + t)) u
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, follow_part α x d hσ h (next k) l u, mul_sum]
    exact sum_congr rfl fun s _ => by ring

/-- **Whoever draws a whole list before the play could draw the next person step by step.** The
chances of the next person depend only on whom the robot has helped so far.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the lists that may be drawn (implicit)
* `[Fintype I]`: there are finitely many persons
* `[Fintype S]`: there are finitely many lists
* `α`: how strongly the robot helps each person
* `x`: how good each end is for each person
* `d`: the person who is taken if no list begins like this
* `σ`, `hσ`: the chance of each list, a probability law
* `h`: for each list the person whom the robot helps in each choice
* `T`: the play
* `u`: a number for each end

The result is the equation of the two means. -/
theorem turns_eq_follow [Fintype I] [Fintype S] (α : I → ℝ) (x : I → Ω → ℝ) (d : I) {σ : S → ℝ}
    (hσ : IsLaw σ) (h : S → ℕ → I) (T : Course Ω) (u : Ω → ℝ) :
    turns α σ h x T u = follow α x (nextBy d σ h) T [] u := by
  have h1 : partOf σ h [] = 1 := by
    rw [← hσ.2]
    exact sum_congr rfl fun s _ => ite_eq_left rfl
  have h2 := follow_part α x d hσ.1 h T [] u
  rw [h1, one_mul] at h2
  rw [h2]
  refine sum_congr rfl fun s _ => ?_
  have h3 : (if past (h s) ([] : List I).length = [] then σ s else 0) = σ s := ite_eq_left rfl
  rw [h3]
  simp only [List.length_nil, zero_add]

end SafeAgents.Constrained.Course
