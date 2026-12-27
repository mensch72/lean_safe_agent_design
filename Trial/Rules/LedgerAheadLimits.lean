import Trial.Rules.LedgerAheadShare
import Trial.Rules.PrincipalsTurnsSpread

/-!
# When a share of the whole play can be promised, and when not

`LedgerAheadShare.lean` promises shares under two conditions: what the choices can take from what a
person would get alone adds up to at most this number, and no single choice takes much of it.

* `Course.stakes_series_le`: separate choices, none of which changes what is offered later, meet the
  first condition if no gain is negative.
* `Course.forEver`: one choice decides for ever whom the robot helps. The first condition holds
  (`Course.stakes_forEver`), but this one choice takes everything. `Course.forEver_no_share`:
  **without a lot, all persons but one get nothing.**
* `Course.fade`: in each choice the robot helps one of two persons, and this takes the part `1 − r`
  of what the other one can still get. For `r` near 1 each choice takes little
  (`Course.fade_steps`), but the losses add up (`Course.fade_stakes`).
  `Course.small_steps_no_share`: **for every `ε > 0` there is such a play in which each person would
  get 1 if the robot did its best for them alone, and each choice changes this by at most `ε`; but
  every way without a lot leaves somebody at most `ε`, and a new lot in every choice leaves
  everybody at most `ε`.**

So a record needs both conditions, a new lot in every choice needs the first one, and one lot before
the play needs none (`Course.once_share`).
-/

namespace SafeAgents.Constrained

open Finset

namespace Course

/-- What the best options of the next choices bring a person.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `y`: for each person and each choice, how good each option is
* `i`: a person

The result: for the number of choices that are left and the number of choices so far, a number. -/
noncomputable def bestRest {I : Type} {n : ℕ} (y : I → ℕ → Fin (n + 1) → ℝ) (i : I) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, t => univ.sup' univ_nonempty (y i t) + bestRest y i k (t + 1)

/-- In separate choices the best for a person is what they have got so far plus what the best
options of the other choices bring.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `y`: for each person and each choice, how good each option is
* `i`: a person
* `k`, `l`: the number of choices that are left, and the options taken so far

The result is an equation. -/
theorem best_series {I : Type} {n : ℕ} (y : I → ℕ → Fin (n + 1) → ℝ) (i : I) :
    ∀ (k : ℕ) (l : List (Fin (n + 1))),
      best (total y i) (series n k l) = total y i l + bestRest y i k l.length
  | 0, l => by
    show total y i l = total y i l + 0
    rw [add_zero]
  | k + 1, l => by
    show (univ.sup' univ_nonempty fun a => best (total y i) (series n k (a :: l))) =
      total y i l + (univ.sup' univ_nonempty (y i l.length) + bestRest y i k (l.length + 1))
    simp only [best_series y i k, total, List.length_cons]
    refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
    · have := le_sup' (y i l.length) (mem_univ a)
      linarith
    · obtain ⟨a, ha⟩ := Finite.exists_max (y i l.length)
      have h1 : univ.sup' univ_nonempty (y i l.length) ≤ y i l.length a :=
        sup'_le _ _ fun b _ => ha b
      have h2 := le_sup' (fun a => y i l.length a + total y i l + bestRest y i k (l.length + 1))
        (mem_univ a)
      linarith

/-- In separate choices all choices together can take at most what their best options bring.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `y`, `h0`: for each person and each choice, how good each option is; never negative for the person
  `i`
* `i`: a person (implicit)
* `k`, `l`: the number of choices that are left, and the options taken so far

The result is an inequality. -/
theorem stakes_series {I : Type} {n : ℕ} {y : I → ℕ → Fin (n + 1) → ℝ} {i : I}
    (h0 : ∀ t a, 0 ≤ y i t a) : ∀ (k : ℕ) (l : List (Fin (n + 1))),
      stakes (best (total y i)) (series n k l) ≤ bestRest y i k l.length
  | 0, _ => le_rfl
  | k + 1, l => by
    show (best (total y i) (series n (k + 1) l) -
        univ.inf' univ_nonempty fun a => best (total y i) (series n k (a :: l))) +
      (univ.sup' univ_nonempty fun a => stakes (best (total y i)) (series n k (a :: l))) ≤
        univ.sup' univ_nonempty (y i l.length) + bestRest y i k (l.length + 1)
    have h1 : (univ.sup' univ_nonempty fun a => stakes (best (total y i)) (series n k (a :: l))) ≤
        bestRest y i k (l.length + 1) := sup'_le _ _ fun a _ => stakes_series h0 k (a :: l)
    have h2 : total y i l + bestRest y i k (l.length + 1) ≤
        univ.inf' univ_nonempty fun a => best (total y i) (series n k (a :: l)) := by
      refine le_inf' _ _ fun a _ => ?_
      rw [best_series, total, List.length_cons]
      linarith [h0 l.length a]
    rw [best_series]
    show total y i l + (univ.sup' univ_nonempty (y i l.length) + bestRest y i k (l.length + 1)) -
      _ + _ ≤ _
    linarith

/-- **If no choice changes what is offered later, the choices can take at most what the person would
get alone**, all together.

* `I`: the persons (implicit)
* `n`: one less than the number of options in each choice (implicit)
* `y`, `h0`: for each person and each choice, how good each option is; never negative for the person
  `i`
* `i`: a person (implicit)
* `k`: the number of choices

The result is an inequality. -/
theorem stakes_series_le {I : Type} {n : ℕ} {y : I → ℕ → Fin (n + 1) → ℝ} {i : I}
    (h0 : ∀ t a, 0 ≤ y i t a) (k : ℕ) :
    stakes (best (total y i)) (series n k []) ≤ best (total y i) (series n k []) := by
  refine (stakes_series h0 k []).trans (le_of_eq ?_)
  rw [best_series]
  show _ = 0 + _
  rw [zero_add]

/-- **One choice that decides for ever** whom the robot helps.

* `n`: two less than the number of persons

The result is a play whose ends are the persons. -/
def forEver (n : ℕ) : Course (Fin (n + 2)) := robot (n + 1) fun k => done k

/-- Each person wants to be the one whom the robot helps.

* `n`: the number of persons (implicit)
* `i`: a person
* `k`: the person whom the robot helps

The result is 1 or 0. -/
noncomputable def mine {n : ℕ} (i k : Fin n) : ℝ := if k = i then 1 else 0

/-- Alone each person would get 1.

* `n`: two less than the number of persons (implicit)
* `i`: a person

The result is an equation. -/
theorem best_forEver {n : ℕ} (i : Fin (n + 2)) : best (mine i) (forEver n) = 1 := by
  show (univ.sup' univ_nonempty fun k : Fin (n + 2) => mine i k) = 1
  refine le_antisymm (sup'_le _ _ fun k _ => ?_) ?_
  · unfold mine
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  · refine le_trans ?_ (le_sup' (fun k => mine i k) (mem_univ i))
    simp [mine]

/-- The choice can take 1 from each person, which is all that they would get alone.

* `n`: two less than the number of persons (implicit)
* `i`: a person

The result is an equation. -/
theorem stakes_forEver {n : ℕ} (i : Fin (n + 2)) : stakes (best (mine i)) (forEver n) = 1 := by
  show (best (mine i) (forEver n) - univ.inf' univ_nonempty fun k : Fin (n + 2) => mine i k) +
    (univ.sup' univ_nonempty fun _ : Fin (n + 2) => (0 : ℝ)) = 1
  have h1 : (univ.inf' univ_nonempty fun k : Fin (n + 2) => mine i k) = 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine le_antisymm ((inf'_le (fun k => mine i k) (mem_univ j)).trans ?_)
      (le_inf' _ _ fun k _ => ?_)
    · simp [mine, hj]
    · unfold mine
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  rw [best_forEver, h1, sup'_const]
  norm_num

/-- **Without a lot, one person gets 1, and all others get nothing.**

* `n`: two less than the number of persons (implicit)
* `f`, `h`: the means of a way to choose without a lot

The result: such a person. -/
theorem forEver_no_share {n : ℕ} {f : (Fin (n + 2) → ℝ) → ℝ} (h : Sure (forEver n) f) :
    ∃ k, f (mine k) = 1 ∧ ∀ i, i ≠ k → f (mine i) = 0 := by
  have h' : Sure (robot (n + 1) fun k : Fin (n + 2) => done k) f := h
  cases h' with
  | robot k h1 =>
    cases h1
    exact ⟨k, by simp [mine], fun i hi => by simp [mine, hi.symm]⟩

/-- **A play in which help for one takes a little from the other**: in each choice the robot helps
one of two persons.

The result: for the number of choices that are left and how often each person has been helped so
far, a play. Its ends are how often each person has been helped. -/
def fade : ℕ → (Fin 2 → ℕ) → Course (Fin 2 → ℕ)
  | 0, c => done c
  | k + 1, c => robot 1 fun a => fade k (Function.update c a (c a + 1))

/-- Each choice for the other person leaves the part `r` of what a person can still get, which is 1
at the start.

* `r`: the part that is left after each choice for the other person
* `i`: a person
* `c`: how often each person has been helped so far

The result is a number. -/
def fadeValue (r : ℝ) (i : Fin 2) (c : Fin 2 → ℕ) : ℝ := r ^ c (1 - i)

/-- The play has no events, so all of its events have proper probabilities.

* `k`, `c`: the number of choices that are left, and how often each person has been helped so far

The result is `Ok`. -/
theorem fade_ok : ∀ (k : ℕ) (c : Fin 2 → ℕ), (fade k c).Ok
  | 0, _ => trivial
  | k + 1, _ => fun _ => fade_ok k _

/-- The play has as many choices as are left.

* `k`, `c`: the number of choices that are left, and how often each person has been helped so far

The result is an equation. -/
theorem fade_choices : ∀ (k : ℕ) (c : Fin 2 → ℕ), (fade k c).choices = k
  | 0, _ => rfl
  | k + 1, c => by
    show (univ.sup fun a : Fin 2 => (fade k (Function.update c a (c a + 1))).choices) + 1 = k + 1
    simp only [fade_choices k]
    rw [sup_const univ_nonempty]

/-- The other one of two persons is not the same one.

* `i`: a person

The result is this fact. -/
theorem other_ne (i : Fin 2) : 1 - i ≠ i := by
  fin_cases i <;> decide

/-- Of two persons, each is the one or the other.

* `i`: a person
* `a`: a person

The result is this fact. -/
theorem two_cases (i a : Fin 2) : a = i ∨ a = 1 - i := by
  fin_cases i <;> fin_cases a <;> decide

/-- Help for a person does not change how often the other one has been helped.

* `c`: how often each person has been helped so far
* `i`: a person

The result is an equation. -/
theorem fade_own (c : Fin 2 → ℕ) (i : Fin 2) :
    Function.update c i (c i + 1) (1 - i) = c (1 - i) :=
  Function.update_of_ne (other_ne i) _ _

/-- Help for the other one counts one more for them.

* `c`: how often each person has been helped so far
* `i`: a person

The result is an equation. -/
theorem fade_other (c : Fin 2 → ℕ) (i : Fin 2) :
    Function.update c (1 - i) (c (1 - i) + 1) (1 - i) = c (1 - i) + 1 :=
  Function.update_self ..

/-- The best for a person is what they can still get: the robot helps them in all choices that are
left.

* `r`: the part that is left after each choice for the other person (implicit)
* `h0`, `h1`: the part that is left is between 0 and 1
* `i`: a person
* `k`, `c`: the number of choices that are left, and how often each person has been helped so far

The result is an equation. -/
theorem best_fade {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (i : Fin 2) :
    ∀ (k : ℕ) (c : Fin 2 → ℕ), best (fadeValue r i) (fade k c) = r ^ c (1 - i)
  | 0, _ => rfl
  | k + 1, c => by
    show (univ.sup' univ_nonempty fun a : Fin 2 =>
      best (fadeValue r i) (fade k (Function.update c a (c a + 1)))) = r ^ c (1 - i)
    simp only [best_fade h0 h1 i k]
    refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
    · rcases two_cases i a with rfl | rfl
      · rw [fade_own]
      · rw [fade_other]
        exact pow_le_pow_of_le_one h0 h1 (Nat.le_succ _)
    · refine le_trans ?_ (le_sup' (fun a => r ^ Function.update c a (c a + 1) (1 - i))
        (mem_univ i))
      rw [fade_own]

/-- **No choice changes by more than `1 − r` what a person can still get.**

* `r`: the part that is left after each choice for the other person (implicit)
* `h0`, `h1`: the part that is left is between 0 and 1
* `i`: a person
* `k`, `c`: the number of choices that are left, and how often each person has been helped so far

The result is `Steps`. -/
theorem fade_steps {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (i : Fin 2) :
    ∀ (k : ℕ) (c : Fin 2 → ℕ), (fade k c).Steps (1 - r) (best (fadeValue r i))
  | 0, _ => trivial
  | k + 1, c => by
    refine ⟨fun a b => ?_, fun a => fade_steps h0 h1 i k _⟩
    show best (fadeValue r i) (fade k (Function.update c a (c a + 1))) -
      best (fadeValue r i) (fade k (Function.update c b (c b + 1))) ≤ 1 - r
    rw [best_fade h0 h1, best_fade h0 h1]
    have hp : r ^ c (1 - i) ≤ 1 := pow_le_one₀ h0 h1
    have hq : 0 ≤ r ^ c (1 - i) := pow_nonneg h0 _
    have hs : r ^ (c (1 - i) + 1) = r ^ c (1 - i) * r := pow_succ ..
    rcases two_cases i a with ha | ha <;> rcases two_cases i b with hb | hb <;>
      rw [ha, hb] <;> simp only [fade_own, fade_other, hs] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 h1), mul_nonneg hq (sub_nonneg.2 h1)]

/-- **All together the choices can take their number times `1 − r`**, times what the person can
still get. So this grows without bound.

* `r`: the part that is left after each choice for the other person (implicit)
* `h0`, `h1`: the part that is left is between 0 and 1
* `i`: a person
* `k`, `c`: the number of choices that are left, and how often each person has been helped so far

The result is an equation. -/
theorem fade_stakes {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (i : Fin 2) :
    ∀ (k : ℕ) (c : Fin 2 → ℕ), stakes (best (fadeValue r i)) (fade k c) =
      k * ((1 - r) * r ^ c (1 - i))
  | 0, _ => by
    show (0 : ℝ) = _
    simp
  | k + 1, c => by
    show (best (fadeValue r i) (fade (k + 1) c) - univ.inf' univ_nonempty fun a : Fin 2 =>
        best (fadeValue r i) (fade k (Function.update c a (c a + 1)))) +
      (univ.sup' univ_nonempty fun a : Fin 2 =>
        stakes (best (fadeValue r i)) (fade k (Function.update c a (c a + 1)))) = _
    simp only [best_fade h0 h1 i, fade_stakes h0 h1 i k]
    have hq : 0 ≤ r ^ c (1 - i) := pow_nonneg h0 _
    have hs : r ^ (c (1 - i) + 1) ≤ r ^ c (1 - i) := pow_le_pow_of_le_one h0 h1 (Nat.le_succ _)
    have hi : (univ.inf' univ_nonempty fun a : Fin 2 =>
        r ^ Function.update c a (c a + 1) (1 - i)) = r ^ (c (1 - i) + 1) := by
      refine le_antisymm ?_ (le_inf' _ _ fun a _ => ?_)
      · refine (inf'_le (fun a => r ^ Function.update c a (c a + 1) (1 - i))
          (mem_univ (1 - i))).trans ?_
        rw [fade_other]
      · rcases two_cases i a with rfl | rfl
        · rw [fade_own]
          exact hs
        · rw [fade_other]
    have hu : (univ.sup' univ_nonempty fun a : Fin 2 =>
        (k : ℝ) * ((1 - r) * r ^ Function.update c a (c a + 1) (1 - i))) =
          k * ((1 - r) * r ^ c (1 - i)) := by
      refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
      · rcases two_cases i a with rfl | rfl
        · rw [fade_own]
        · rw [fade_other]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sub_nonneg.2 h1))
            (Nat.cast_nonneg k)
      · refine le_trans ?_ (le_sup' (fun a => (k : ℝ) *
          ((1 - r) * r ^ Function.update c a (c a + 1) (1 - i))) (mem_univ i))
        rw [fade_own]
    rw [hi, hu, pow_succ]
    push_cast
    ring

/-- A way to choose without a lot leads to one end, and there each choice has helped one of the two.

* `k`, `c`: the number of choices that are left, and how often each person has been helped so far
* `f`: the means of a way to choose without a lot (implicit)

The result: such an end. -/
theorem fade_sure : ∀ (k : ℕ) (c : Fin 2 → ℕ) {f : ((Fin 2 → ℕ) → ℝ) → ℝ},
    Sure (fade k c) f → ∃ d : Fin 2 → ℕ, (∀ u, f u = u d) ∧ d 0 + d 1 = c 0 + c 1 + k
  | 0, c, f, h => by
    have h' : Sure (done c) f := h
    cases h'
    exact ⟨c, fun _ => rfl, rfl⟩
  | k + 1, c, f, h => by
    have h' : Sure (robot 1 fun a => fade k (Function.update c a (c a + 1))) f := h
    cases h' with
    | robot a h1 =>
      obtain ⟨d, hd, hs⟩ := fade_sure k _ h1
      refine ⟨d, hd, hs.trans ?_⟩
      have : Function.update c a (c a + 1) 0 + Function.update c a (c a + 1) 1 =
          c 0 + c 1 + 1 := by
        fin_cases a <;> simp <;> ring
      rw [this]
      ring

/-- What new lots with fixed chances give a person on average.

* `r`: the part that is left after each choice for the other person
* `p`, `w`, `hp`: lots that help each person with the same chance in every choice, and these chances
* `i`: a person
* `k`, `c`: the number of choices that are left, and how often each person has been helped so far

The result is an equation. -/
theorem worth_fade (r : ℝ) {p : Ahead (Fin 2 → ℕ)} {w : Fin 2 → ℝ} (hp : ∀ next, p 1 next = w)
    (i : Fin 2) : ∀ (k : ℕ) (c : Fin 2 → ℕ),
      worth p (fadeValue r i) (fade k c) = r ^ c (1 - i) * (w i + w (1 - i) * r) ^ k
  | 0, c => by
    show r ^ c (1 - i) = _
    simp
  | k + 1, c => by
    show ∑ a : Fin 2, p 1 _ a *
      worth p (fadeValue r i) (fade k (Function.update c a (c a + 1))) = _
    simp only [hp, worth_fade r hp i k]
    have e : ∀ g : Fin 2 → ℝ, ∑ a, g a = g i + g (1 - i) := fun g => by
      fin_cases i <;> simp [Fin.sum_univ_two, add_comm]
    rw [e, fade_own, fade_other, pow_succ, pow_succ]
    ring

/-- **Small steps are not enough for a share.** There is a play in which each person would get 1
alone and each choice changes this by at most `ε`; but every way without a lot leaves somebody at
most `ε`, and a new lot in every choice with the chances `w` leaves everybody at most `ε`.

* `w`, `hw`, `hpos`: the chances of two persons, which are positive and add up to 1
* `ε`, `hε`: a positive number

The result: such a play, given by its number of choices and the part that is left. -/
theorem small_steps_no_share {w : Fin 2 → ℝ} (hw : IsLaw w) (hpos : ∀ i, 0 < w i) {ε : ℝ}
    (hε : 0 < ε) : ∃ (K : ℕ) (r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ i, best (fadeValue r i) (fade K 0) = 1) ∧
      (∀ i, (fade K 0).Steps ε (best (fadeValue r i))) ∧
      (∀ f, Sure (fade K 0) f → ∃ i, f (fadeValue r i) ≤ ε) ∧
      ∀ p : Ahead (Fin 2 → ℕ), (∀ next, p 1 next = w) →
        ∀ i, worth p (fadeValue r i) (fade K 0) ≤ ε := by
  set δ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right ..
  set r := 1 - δ with hr
  have h0 : 0 < r := by linarith
  have h1 : r < 1 := by linarith
  have hsum : ∀ i, w i + w (1 - i) = 1 := fun i => by
    have := hw.2
    rw [Fin.sum_univ_two] at this
    fin_cases i
    · simpa using this
    · simpa [add_comm] using this
  have hq1 : ∀ i, w i + w (1 - i) * r < 1 := fun i => by
    have a := hsum i
    have b := mul_lt_mul_of_pos_left h1 (hpos (1 - i))
    linarith
  have hq0 : ∀ i, 0 ≤ w i + w (1 - i) * r := fun i =>
    add_nonneg (hpos i).le (mul_nonneg (hpos _).le h0.le)
  set s := max r (max (w 0 + w (1 - 0) * r) (w 1 + w (1 - 1) * r)) with hs
  have hs1 : s < 1 := max_lt h1 (max_lt (hq1 0) (hq1 1))
  have hs0 : 0 ≤ s := h0.le.trans (le_max_left ..)
  have hqs : ∀ i, w i + w (1 - i) * r ≤ s := fun i => by
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_right r _)
    · exact (le_max_right _ _).trans (le_max_right r _)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hs1
  refine ⟨2 * M, r, h0, h1, fun i => ?_, fun i => ?_, fun f hf => ?_, fun p hp i => ?_⟩
  · rw [best_fade h0.le h1.le]
    simp
  · have a := fade_steps h0.le h1.le i (2 * M) 0
    have b : 1 - r ≤ ε := by
      have := min_le_left ε (1 / 2)
      linarith
    exact a.mono b
  · obtain ⟨d, hd, hsum'⟩ := fade_sure (2 * M) 0 hf
    have hc : ∃ i, M ≤ d (1 - i) := by
      by_contra hcon
      simp only [not_exists, not_le] at hcon
      have a := hcon 0
      have b := hcon 1
      simp only [sub_zero, sub_self] at a b
      simp only [Pi.zero_apply] at hsum'
      omega
    obtain ⟨i, hi⟩ := hc
    refine ⟨i, ?_⟩
    rw [hd]
    calc r ^ d (1 - i) ≤ r ^ M := pow_le_pow_of_le_one h0.le h1.le hi
      _ ≤ s ^ M := pow_le_pow_left₀ h0.le (le_max_left ..) M
      _ ≤ ε := hM.le
  · rw [worth_fade r hp]
    simp only [Pi.zero_apply, pow_zero, one_mul]
    calc (w i + w (1 - i) * r) ^ (2 * M) ≤ (w i + w (1 - i) * r) ^ M :=
          pow_le_pow_of_le_one (hq0 i) (hq1 i).le (by omega)
      _ ≤ s ^ M := pow_le_pow_left₀ (hq0 i) (hqs i) M
      _ ≤ ε := hM.le

end Course

end SafeAgents.Constrained
