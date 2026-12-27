import Trial.Rules.LedgerAhead
import Trial.Rules.PrincipalsPlayGain

/-!
# Shares of what a person gets if the robot helps them alone, where choices change what comes later

Let `help i` be the way in which the robot would help person `i` alone, any way that only looks
ahead. Let `V_i` be what person `i` gets then on average, from each point of the play on, and `Z_i`
what the choices can take from `V_i`, added up over the play (`Course.stakes`). A lot falls on
person `i` with the chance `w i`.

* `Course.lots_share`: **a new lot in every choice gives person `i` at least `V_i − (1 − w i) Z_i`**
  on average. In it the robot acts as if it would help this one person from then on.
* `Course.each_share`: in `Course.lotEach` the values of the actions are computed for what really
  follows, with all later lots. There the same holds, less `w i · softness 0 T / α i`, if `V_i` is
  the best that the robot could do for person `i`: this is what the softness of the help costs them.
* `Course.record_share`: **a record gives everybody at least `V_i − (1 − w i) Z_i − G √(K ln N / 2)`
  without a lot**, on average over chance, if no choice changes a number `V_i` by more than `G`.
* `Course.share_of_stakes`: if `Z_i ≤ V_i`, then `V_i − (1 − w i) Z_i ≥ w i V_i`. So everybody gets
  the share `w i` of `V_i`, up to the last term.
* `Course.record_for_lots`: **a record can replace any lots that only look ahead.** Everybody gets
  at least what the lots give on average, less `G √(K ln N / 2)`, where `G` bounds what a choice
  changes of these means.

Two ways to help one person alone: `Course.softly`, for which `V_i` is `Course.alone`, and
`Course.greedy`, for which it is `Course.best`. `Course.eachLot` writes `Course.lotEach` as lots
that only look ahead. One lot before the play gives the share `w i` in every play, without any
condition (`Course.once_share`).
-/

namespace SafeAgents.Constrained

open Finset

namespace Course

variable {Ω I : Type}

/-- What holds with a bound holds with a greater one.

* `Ω`: the ends of the play (implicit)
* `G`, `G'`, `hG`: two bounds, the second one at least as great
* `V`: a number for each point of the play (implicit)
* `T`: the play (implicit)

The result is an implication. -/
theorem Steps.mono {G G' : ℝ} (hG : G ≤ G') {V : Course Ω → ℝ} :
    ∀ {T : Course Ω}, T.Steps G V → T.Steps G' V
  | done _, _ => trivial
  | robot _ _, h => ⟨fun k l => (h.1 k l).trans hG, fun k => (h.2 k).mono hG⟩
  | chance _ _ _, h => fun k => (h k).mono hG

/-- What the lots give on average is a promise, and the record reads it.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `s`: the lots
* `x`: for each person, how good each end is

The result is `Promise`. -/
theorem promise_lots (s : Ahead Ω) (x : I → Ω → ℝ) :
    Promise s x (fun i => worth s (x i)) fun i => worth s (x i) where
  done _ _ := le_rfl
  robot i n next k := by
    show ∑ j, s n next j * worth s (x i) (next j) ≤ _
    linarith
  chance _ _ _ _ := le_rfl

/-- **A record can replace the lots**: everybody gets at least what the lots give on average, less
`G √(K ln N / 2)`.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `hI`: there are at least two persons
* `G`, `hG`: the bound, which is positive
* `K`, `hK`, `hn`: a positive number of choices, which no way through the play exceeds
* `s`, `hs`: the lots, which are laws
* `x`: for each person, how good each end is
* `T`, `hT`: the play; its events have proper probabilities
* `hS`: no choice changes by more than `G` what a person gets on average with the lots

The result: there is a way to choose without a lot that gives each person at least this, on average
over chance. -/
theorem record_for_lots [Fintype I] (hI : 2 ≤ Fintype.card I) {G : ℝ} (hG : 0 < G) {K : ℕ}
    (hK : 0 < K) {s : Ahead Ω} (hs : ∀ n next, IsLaw (s n next)) (x : I → Ω → ℝ) {T : Course Ω}
    (hT : T.Ok) (hS : ∀ i, T.Steps G (worth s (x i))) (hn : T.choices ≤ K) :
    ∃ f, Sure T f ∧
      ∀ i, worth s (x i) T - G * √(K * Real.log (Fintype.card I) / 2) ≤ f (x i) :=
  (promise_lots s x).kept hI hG hK hs hT hS hn

/-- **A new lot in every choice** decides whom the robot helps in this choice, as if it would help
this person alone from then on.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `w`: the chances of the persons
* `help`: for each person, the way in which the robot would help them alone

The result is lots that only look ahead. -/
noncomputable def mixed [Fintype I] (w : I → ℝ) (help : I → Ahead Ω) : Ahead Ω :=
  fun n next k => ∑ i, w i * help i n next k

/-- These lots are laws.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `w`, `hw`: the chances of the persons, which add up to 1
* `help`, `hh`: for each person, the way in which the robot would help them alone; it is a law at
  each choice
* `n`: one less than the number of actions
* `next`: the rest of the play after each action

The result is `IsLaw`. -/
theorem mixed_law [Fintype I] {w : I → ℝ} (hw : IsLaw w) {help : I → Ahead Ω}
    (hh : ∀ i n next, IsLaw (help i n next)) (n : ℕ) (next : Fin (n + 1) → Course Ω) :
    IsLaw (mixed w help n next) := by
  refine ⟨fun k => sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hh i n next).1 k), ?_⟩
  show ∑ k, ∑ i, w i * help i n next k = 1
  rw [sum_comm]
  simp only [← mul_sum, (hh _ n next).2, mul_one, hw.2]

/-- With a new lot in every choice, `V_i − (1 − w i) Z_i` is a promise if the record reads `V_i`,
what person `i` gets if the robot helps them alone. `Z_i` is what the choices can take from it,
added up.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `w`, `hw`: the chances of the persons, which add up to 1
* `help`, `hh`: for each person, the way in which the robot would help them alone; it is a law at
  each choice
* `x`: for each person, how good each end is

The result is `Promise`. -/
theorem promise_share [Fintype I] {w : I → ℝ} (hw : IsLaw w) {help : I → Ahead Ω}
    (hh : ∀ i n next, IsLaw (help i n next)) (x : I → Ω → ℝ) :
    Promise (mixed w help) x (fun i => worth (help i) (x i)) fun i T =>
      worth (help i) (x i) T - (1 - w i) * stakes (worth (help i) (x i)) T where
  done i ω := by
    show x i ω - (1 - w i) * 0 ≤ x i ω
    linarith
  robot i n next k := by
    classical
    set V := worth (help i) (x i) with hV
    set m := univ.inf' univ_nonempty fun k => V (next k) with hm
    set S := univ.sup' univ_nonempty fun k => stakes V (next k) with hS
    have h1 : stakes V (robot n next) = (V (robot n next) - m) + S := rfl
    have h2 : stakes V (next k) ≤ S := le_sup' (fun k => stakes V (next k)) (mem_univ k)
    have h3 : V (robot n next) = ∑ j, help i n next j * V (next j) := rfl
    have hle : ∀ l, m ≤ ∑ j, help l n next j * V (next j) := fun l => by
      calc m = ∑ j, help l n next j * m := by rw [← sum_mul, (hh l n next).2, one_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (inf'_le (fun k => V (next k)) (mem_univ j)) ((hh l n next).1 j)
    have hw1 : w i ≤ 1 := hw.2 ▸ single_le_sum (fun j _ => hw.1 j) (mem_univ i)
    have h4 : ∑ j, mixed w help n next j * V (next j) =
        ∑ l, w l * ∑ j, help l n next j * V (next j) := by
      simp only [mixed, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
    have h5 : w i * V (robot n next) + (1 - w i) * m ≤
        ∑ l, w l * ∑ j, help l n next j * V (next j) := by
      rw [← add_sum_erase univ _ (mem_univ i), h3]
      have a : ∑ l ∈ univ.erase i, w l * m ≤
          ∑ l ∈ univ.erase i, w l * ∑ j, help l n next j * V (next j) :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hle l) (hw.1 l)
      have b : ∑ l ∈ univ.erase i, w l * m = (1 - w i) * m := by
        rw [← sum_mul]
        have := add_sum_erase univ w (mem_univ i)
        rw [hw.2] at this
        rw [← this]
        ring
      linarith
    have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hw1)
    show V (robot n next) - (1 - w i) * stakes V (robot n next) ≤
      V (next k) - (1 - w i) * stakes V (next k) +
        (∑ j, mixed w help n next j * V (next j) - V (next k))
    rw [h1, h4]
    linarith
  chance i n q next := by
    show ∑ k, q k * worth (help i) (x i) (next k) -
        (1 - w i) * ∑ k, q k * stakes (worth (help i) (x i)) (next k) ≤ _
    rw [mul_sum, ← sum_sub_distrib]
    exact (sum_congr rfl fun k _ => by ring).le

/-- **What a new lot in every choice gives**: at least `V_i − (1 − w i) Z_i` on average.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `w`, `hw`: the chances of the persons, which add up to 1
* `help`, `hh`: for each person, the way in which the robot would help them alone; it is a law at
  each choice
* `x`: for each person, how good each end is
* `i`: a person
* `T`, `hT`: the play; its events have proper probabilities

The result is an inequality. -/
theorem lots_share [Fintype I] {w : I → ℝ} (hw : IsLaw w) {help : I → Ahead Ω}
    (hh : ∀ i n next, IsLaw (help i n next)) (x : I → Ω → ℝ) (i : I) {T : Course Ω}
    (hT : T.Ok) : worth (help i) (x i) T - (1 - w i) * stakes (worth (help i) (x i)) T ≤
      worth (mixed w help) (x i) T :=
  (promise_share hw hh x).le_worth (mixed_law hw hh) i hT

/-- **What a record gives without a lot**: at least `V_i − (1 − w i) Z_i − G √(K ln N / 2)` for
everybody.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `hI`: there are at least two persons
* `G`, `hG`: the bound, which is positive
* `K`, `hK`, `hn`: a positive number of choices, which no way through the play exceeds
* `w`, `hw`: the chances of the persons, which add up to 1
* `help`, `hh`: for each person, the way in which the robot would help them alone; it is a law at
  each choice
* `x`: for each person, how good each end is
* `T`, `hT`: the play; its events have proper probabilities
* `hS`: no choice changes by more than `G` what a person would still get alone

The result: there is a way to choose without a lot that gives each person at least this, on average
over chance. -/
theorem record_share [Fintype I] (hI : 2 ≤ Fintype.card I) {G : ℝ} (hG : 0 < G) {K : ℕ}
    (hK : 0 < K) {w : I → ℝ} (hw : IsLaw w) {help : I → Ahead Ω}
    (hh : ∀ i n next, IsLaw (help i n next)) (x : I → Ω → ℝ) {T : Course Ω} (hT : T.Ok)
    (hS : ∀ i, T.Steps G (worth (help i) (x i))) (hn : T.choices ≤ K) :
    ∃ f, Sure T f ∧ ∀ i, worth (help i) (x i) T -
      (1 - w i) * stakes (worth (help i) (x i)) T -
        G * √(K * Real.log (Fintype.card I) / 2) ≤ f (x i) :=
  (promise_share hw hh x).kept hI hG hK (mixed_law hw hh) hT hS hn

/-- If the choices can take at most what a person gets alone, the promise is at least the share `w`
of it.

* `w`, `hw`: a chance, at most 1
* `v`, `z`, `h`: what a person gets alone, and what the choices can take from it, which is no more

The result is an inequality. -/
theorem share_of_stakes {w v z : ℝ} (hw : w ≤ 1) (h : z ≤ v) : w * v ≤ v - (1 - w) * z := by
  nlinarith

/-- The way in which the robot helps one person alone with the strength `α`, as in `alone`.

* `Ω`: the ends of the play (implicit)
* `α`: the strength of the help
* `y`: how good each end is for the person

The result is lots that only look ahead. -/
noncomputable def softly (α : ℝ) (y : Ω → ℝ) : Ahead Ω :=
  fun _ next => soft α fun j => alone α y (next j) y

/-- With it the mean of a number at the end is `alone`.

* `Ω`: the ends of the play (implicit)
* `α`: the strength of the help
* `y`: how good each end is for the person
* `u`: a number for each end
* `T`: the play

The result is an equation. -/
theorem worth_softly (α : ℝ) (y u : Ω → ℝ) :
    ∀ T : Course Ω, worth (softly α y) u T = alone α y T u
  | done _ => rfl
  | robot n next => by
    show ∑ k, soft α (fun j => alone α y (next j) y) k * worth (softly α y) u (next k) =
      ∑ k, soft α (fun j => alone α y (next j) y) k * alone α y (next k) u
    exact sum_congr rfl fun k _ => by rw [worth_softly α y u (next k)]
  | chance _ q next => by
    show ∑ k, q k * worth (softly α y) u (next k) = ∑ k, q k * alone α y (next k) u
    exact sum_congr rfl fun k _ => by rw [worth_softly α y u (next k)]

/-- A new lot in every choice, where the values are computed for what really follows, as in
`lotEach`.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `w`: the chances of the persons
* `x`: for each person, how good each end is

The result is lots that only look ahead. -/
noncomputable def eachLot [Fintype I] (α w : I → ℝ) (x : I → Ω → ℝ) : Ahead Ω :=
  fun _ next k => ∑ i, w i * soft (α i) (fun j => lotEach α w x (next j) (x i)) k

/-- With it the mean of a number at the end is `lotEach`.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person
* `w`: the chances of the persons
* `x`: for each person, how good each end is
* `u`: a number for each end
* `T`: the play

The result is an equation. -/
theorem worth_eachLot [Fintype I] (α w : I → ℝ) (x : I → Ω → ℝ) (u : Ω → ℝ) :
    ∀ T : Course Ω, worth (eachLot α w x) u T = lotEach α w x T u
  | done _ => rfl
  | robot n next => by
    show ∑ k, eachLot α w x n next k * worth (eachLot α w x) u (next k) =
      ∑ k, eachLot α w x n next k * lotEach α w x (next k) u
    exact sum_congr rfl fun k _ => by rw [worth_eachLot α w x u (next k)]
  | chance _ q next => by
    show ∑ k, q k * worth (eachLot α w x) u (next k) = ∑ k, q k * lotEach α w x (next k) u
    exact sum_congr rfl fun k _ => by rw [worth_eachLot α w x u (next k)]

open Classical in
/-- The way in which the robot does its best for one person alone.

* `Ω`: the ends of the play (implicit)
* `y`: how good each end is for the person

The result is lots that only look ahead; each of them gives one action for sure. -/
noncomputable def greedy (y : Ω → ℝ) : Ahead Ω := fun _ next k =>
  if k = (Finite.exists_max fun j => best y (next j)).choose then 1 else 0

/-- These lots are laws.

* `Ω`: the ends of the play (implicit)
* `y`: how good each end is for the person
* `n`: one less than the number of actions
* `next`: the rest of the play after each action

The result is `IsLaw`. -/
theorem greedy_law (y : Ω → ℝ) (n : ℕ) (next : Fin (n + 1) → Course Ω) :
    IsLaw (greedy y n next) := by
  classical
  refine ⟨fun k => ?_, ?_⟩
  · unfold greedy
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · simp [greedy]

/-- With it the person gets `best` on average.

* `Ω`: the ends of the play (implicit)
* `y`: how good each end is for the person
* `T`: the play

The result is an equation. -/
theorem worth_greedy (y : Ω → ℝ) : ∀ T : Course Ω, worth (greedy y) y T = best y T
  | done _ => rfl
  | robot n next => by
    classical
    have hm := (Finite.exists_max fun j => best y (next j)).choose_spec
    show ∑ k, greedy y n next k * worth (greedy y) y (next k) =
      univ.sup' univ_nonempty fun k => best y (next k)
    have h1 : ∑ k, greedy y n next k * worth (greedy y) y (next k) =
        best y (next (Finite.exists_max fun j => best y (next j)).choose) := by
      simp only [worth_greedy y (next _), greedy, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, ite_true]
    rw [h1]
    exact le_antisymm (le_sup' (fun k => best y (next k)) (mem_univ _))
      (sup'_le _ _ fun k _ => hm k)
  | chance _ q next => by
    show ∑ k, q k * worth (greedy y) y (next k) = ∑ k, q k * best y (next k)
    exact sum_congr rfl fun k _ => by rw [worth_greedy y (next k)]

/-- Soft help with the strength `α` loses in one choice at most the logarithm of the number of
actions, divided by `α`, against any one action.

* `α`, `hα`: the strength of the help, a positive number
* `n`: one less than the number of actions (implicit)
* `q`: the value of each action
* `k`: the action

The result is an inequality. -/
theorem soft_ge {α : ℝ} (hα : 0 < α) {n : ℕ} (q : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    q k - Real.log (n + 1) / α ≤ ∑ j, soft α q j * q j := by
  have h3 := soft_loss (fun j => α * q j) k
  have h4 : ∑ j, soft 1 (fun j => α * q j) j * (α * q j) =
      α * ∑ j, soft 1 (fun j => α * q j) j * q j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h4] at h3
  rw [soft_one, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hα]
  linarith

/-- **What a new lot in every choice gives if the values are computed for what really follows**, as
in `lotEach`: at least `V_i − (1 − w i) Z_i` on average, less `w i · softness 0 T / α i`. Here `V_i`
is the best that the robot could do for person `i`, and `Z_i` what the choices can take from it,
added up.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of the help for each person (implicit)
* `w`, `hw`: the chances of the persons, which add up to 1
* `x`: for each person, how good each end is
* `i`, `hα`: a person for whom the strength is positive
* `T`: the play (implicit)

The result: if the events of the play have proper probabilities, an inequality. -/
theorem each_share [Fintype I] {α w : I → ℝ} (hw : IsLaw w) (x : I → Ω → ℝ) {i : I}
    (hα : 0 < α i) : ∀ {T : Course Ω}, T.Ok →
      best (x i) T - (1 - w i) * stakes (best (x i)) T - w i * (softness 0 T / α i) ≤
        lotEach α w x T (x i)
  | done ω, _ => by simp [best, softness, lotEach, stakes]
  | robot n next, h => by
    classical
    have hw1 : w i ≤ 1 := hw.2 ▸ single_le_sum (fun j _ => hw.1 j) (mem_univ i)
    have IH := fun k => each_share hw x hα (h k)
    set V := best (x i) with hV
    set U : Fin (n + 1) → ℝ := fun k => lotEach α w x (next k) (x i) with hU
    set m := univ.inf' univ_nonempty fun k => V (next k) with hm
    set S := univ.sup' univ_nonempty fun k => stakes V (next k) with hS
    set L := univ.sup' univ_nonempty fun k => softness 0 (next k) with hL
    have h1 : stakes V (robot n next) = (V (robot n next) - m) + S := rfl
    have h2 : softness 0 (robot n next) = 0 + Real.log (n + 1) + L := rfl
    have hk : ∀ k, V (next k) - (1 - w i) * S - w i * (L / α i) ≤ U k := fun k => by
      have a : stakes V (next k) ≤ S := le_sup' (fun k => stakes V (next k)) (mem_univ k)
      have b : softness 0 (next k) ≤ L := le_sup' (fun k => softness 0 (next k)) (mem_univ k)
      have c := mul_le_mul_of_nonneg_left a (sub_nonneg.2 hw1)
      have d := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b hα.le) (hw.1 i)
      have := IH k
      linarith
    obtain ⟨k, _, hbest⟩ := exists_mem_eq_sup' univ_nonempty fun k => V (next k)
    have hb : V (robot n next) = V (next k) := hbest
    have own := soft_ge hα U k
    have all : ∀ l, m - (1 - w i) * S - w i * (L / α i) ≤
        ∑ j, soft (α l) (fun j => lotEach α w x (next j) (x l)) j * U j := fun l => by
      have hs := soft_law (α l) fun j => lotEach α w x (next j) (x l)
      calc m - (1 - w i) * S - w i * (L / α i)
          = ∑ j, soft (α l) (fun j => lotEach α w x (next j) (x l)) j *
              (m - (1 - w i) * S - w i * (L / α i)) := by rw [← sum_mul, hs.2, one_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
            have a : m ≤ V (next j) := inf'_le (fun k => V (next k)) (mem_univ j)
            linarith [hk j]) (hs.1 j)
    have h4 : lotEach α w x (robot n next) (x i) =
        ∑ l, w l * ∑ j, soft (α l) (fun j => lotEach α w x (next j) (x l)) j * U j := by
      show ∑ j, (∑ l, w l * soft (α l) (fun j => lotEach α w x (next j) (x l)) j) * U j = _
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
    rw [h4, h1, h2, ← add_sum_erase univ _ (mem_univ i)]
    have a : ∑ l ∈ univ.erase i, w l * (m - (1 - w i) * S - w i * (L / α i)) ≤
        ∑ l ∈ univ.erase i, w l *
          ∑ j, soft (α l) (fun j => lotEach α w x (next j) (x l)) j * U j :=
      sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (all l) (hw.1 l)
    have b : ∑ l ∈ univ.erase i, w l * (m - (1 - w i) * S - w i * (L / α i)) =
        (1 - w i) * (m - (1 - w i) * S - w i * (L / α i)) := by
      rw [← sum_mul]
      have := add_sum_erase univ w (mem_univ i)
      rw [hw.2] at this
      rw [← this]
      ring
    have c := mul_le_mul_of_nonneg_left (own.trans' (sub_le_sub_right (hk k) _)) (hw.1 i)
    have e : (0 + Real.log (n + 1) + L) / α i = Real.log (n + 1) / α i + L / α i := by ring
    rw [e]
    rw [hb]
    have f : w i * (V (next k) - (1 - w i) * S - w i * (L / α i) - Real.log (↑n + 1) / α i) =
      w i * V (next k) - w i * (1 - w i) * S - w i * (w i * (L / α i)) -
        w i * (Real.log (↑n + 1) / α i) := by ring
    rw [f] at c
    have g : (1 - w i) * (m - (1 - w i) * S - w i * (L / α i)) =
      (1 - w i) * m - (1 - w i) * (1 - w i) * S - (1 - w i) * (w i * (L / α i)) := by ring
    rw [g] at b
    linarith
  | chance n q next, h => by
    have IH := fun k => each_share hw x hα (h.2 k)
    show ∑ k, q k * best (x i) (next k) - (1 - w i) * ∑ k, q k * stakes (best (x i)) (next k) -
      w i * ((∑ k, q k * softness 0 (next k)) / α i) ≤ ∑ k, q k * lotEach α w x (next k) (x i)
    rw [sum_div, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (IH k) (h.1.1 k)
    calc _ = q k * (best (x i) (next k) - (1 - w i) * stakes (best (x i)) (next k) -
        w i * (softness 0 (next k) / α i)) := by ring
      _ ≤ _ := this

end Course

end SafeAgents.Constrained
