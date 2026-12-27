import Trial.Rules.LedgerLimits

/-!
# Totals that stay close, or shares: no way to help has both

The plays are those of `LedgerLimits.lean`: each action helps one person, and only this person
gains. A second idea for help with a record is to look at the totals of the persons and not at what
the lot would give: `leastFirst m` helps the one who has got least so far, counted per `m j`. The
number `m j` can be the number of humans that player `j` stands for.

* `leastFirst_close`: with this way the totals `got_i/m_i` never differ by more than `G/m_i`.
  `leastFirst_iff`: among the ways that do not read the gains on offer, these are exactly the ones
  that always help somebody who has got least.
* `close_level`: let the gains be the same in all `n` choices. With any way whose totals stay close,
  everybody ends near the same level `n/∑_k (m_k/g_k)`. A person with small gains holds all others
  down to their level (`close_held_down`).
* `not_close_and_shares`: no way to help keeps the totals close and also gives everybody some part
  `θ > 0` of what is due, up to a constant.
* `close_takeOver` and `shares_no_takeOver`: the robot learns the gains from what people say or do.
  Where the totals stay close, who reports small gains is helped in nearly all choices. Where
  everybody gets nearly their share, nobody can bring the robot to help them in much more than the
  part `1 − θ(1 − c_i)` of the choices. Both are for gains that are the same in all choices.
* `blind_not_close` and `blind_no_shares`: a way that ignores the gains, for example taking turns by
  a fixed plan, has neither of the two properties.
-/

namespace SafeAgents.Ledger

open Finset

variable {P : Type}

/-- somebody has got least, counted per `m j`.

* `P`: the persons (implicit)
* `[Finite P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `m`: by what the total of each person is divided
* `T`: what each person has got so far

The result is such a person. -/
theorem exists_behind [Finite P] [Nonempty P] (m T : P → ℝ) : ∃ a, ∀ b, T a / m a ≤ T b / m b :=
  Finite.exists_min _

/-- somebody who has got least, counted per `m j`.

* `P`: the persons (implicit)
* `[Finite P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `m`: by what the total of each person is divided
* `T`: what each person has got so far

The result is a person. -/
noncomputable def lastOne [Finite P] [Nonempty P] (m T : P → ℝ) : P := (exists_behind m T).choose

/-- what a person has got so far if the robot always helps somebody who has got least.

* `P`: the persons (implicit)
* `[Finite P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `m`: by what the total of each person is divided

The result is a number. -/
noncomputable def evenKept [Finite P] [Nonempty P] (m : P → ℝ) : List (Offer P P) → P → ℝ
  | [], _ => 0
  | o :: l, j => evenKept m l j + o.gain (lastOne m (evenKept m l)) j

/-- **the way that helps the one who has got least so far**, counted per `m j`.

* `P`: the persons (implicit)
* `[Finite P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `m`: by what the total of each person is divided

The result is the person who is helped, given the list of all offers with the present one first. -/
noncomputable def leastFirst [Finite P] [Nonempty P] (m : P → ℝ) : List (Offer P P) → P
  | [] => Classical.arbitrary P
  | _ :: l => lastOne m (evenKept m l)

/-- the record of the robot is right.

* `P`: the persons (implicit)
* `[Finite P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `m`: by what the total of each person is divided
* `l`: the offers of the play so far, the newest first
* `j`: the person

The result is the equation. -/
theorem got_leastFirst [Finite P] [Nonempty P] (m : P → ℝ) : ∀ (l : List (Offer P P)) (j : P),
    got (leastFirst m) l j = evenKept m l j
  | [], _ => rfl
  | o :: l, j => by
    show got (leastFirst m) l j + o.gain (leastFirst m (o :: l)) j = _
    rw [got_leastFirst m l j]
    rfl

variable [DecidableEq P]

/-- **if the one who has got least is always helped, the totals never differ by more than one
gain.**

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Finite P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `c`: the chance of each person in the lot (implicit)
* `m`: by what the total of each person is divided (implicit)
* `hm`: `∀ (j : P), 0 < m j`
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 ≤ G`
* `l`: the offers of the play so far, the newest first (implicit)

The result is the inequality for every play and any two persons. -/
theorem leastFirst_close [Finite P] [Nonempty P] {c m : P → ℝ} (hm : ∀ j, 0 < m j) {G : ℝ}
    (hG : 0 ≤ G) : ∀ {l : List (Offer P P)}, OwnPlay c G l → ∀ i j,
      got (leastFirst m) l i / m i ≤ got (leastFirst m) l j / m j + G / m i
  | [], _, i, j => by
    simp only [got, zero_div, zero_add]
    exact div_nonneg hG (hm i).le
  | o :: l, h, i, j => by
    have ih := leastFirst_close (l := l) hm hG (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) i j
    obtain ⟨g, hg, rfl⟩ := h o (List.mem_cons_self ..)
    have ha := (exists_behind m (evenKept m l)).choose_spec
    rw [got_own, got_own]
    simp only [got_leastFirst] at ih ⊢
    show (evenKept m l i + if lastOne m (evenKept m l) = i then g i else 0) / m i ≤
      (evenKept m l j + if lastOne m (evenKept m l) = j then g j else 0) / m j + G / m i
    have pj : 0 ≤ (if lastOne m (evenKept m l) = j then g j else 0) / m j :=
      div_nonneg (by split_ifs; exacts [(hg j).1, le_rfl]) (hm j).le
    rw [add_div, add_div]
    by_cases hi : lastOne m (evenKept m l) = i
    · rw [ite_eq_left hi]
      have h1 : evenKept m l i / m i ≤ evenKept m l j / m j := by
        have := ha j
        rwa [show (exists_behind m (evenKept m l)).choose = i from hi] at this
      have h2 := div_le_div_of_nonneg_right (hg i).2 (hm i).le
      linarith
    · rw [ite_eq_right hi, zero_div, add_zero]
      linarith

/-- **which ways keep the totals so close.** Among the ways that do not read the gains on offer,
exactly those that always help somebody who has got least.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Finite P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `m`: by what the total of each person is divided (implicit)
* `hm`: `∀ (j : P), 0 < m j`
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 ≤ G`
* `w`: the way to help (implicit)
* `hw`: `∀ (g g' : P → ℝ) (l : List (Offer P P)), w (own c g :: l) = w (own c g' :: l)`

The result is the equivalence. -/
theorem leastFirst_iff [Finite P] {c m : P → ℝ} (hm : ∀ j, 0 < m j) {G : ℝ} (hG : 0 ≤ G)
    {w : List (Offer P P) → P} (hw : ∀ g g' : P → ℝ, ∀ l, w (own c g :: l) = w (own c g' :: l)) :
    (∀ l, OwnPlay c G l → ∀ i j, got w l i / m i ≤ got w l j / m j + G / m i) ↔
      ∀ l, OwnPlay c G l → ∀ (g : P → ℝ) b,
        got w l (w (own c g :: l)) / m (w (own c g :: l)) ≤ got w l b / m b := by
  constructor
  · intro h l hl g b
    set a := w (own c g :: l) with ha
    by_cases hab : a = b
    · rw [hab]
    · have h1 := h _ (hl.cons (g := fun _ => G) fun _ => ⟨hG, le_rfl⟩) a b
      rw [got_own, got_own, hw (fun _ => G) g l, ← ha, ite_eq_left rfl, ite_eq_right hab, add_zero,
        add_div] at h1
      linarith
  · intro h l
    induction l with
    | nil =>
      intro _ i j
      simp only [got, zero_div, zero_add]
      exact div_nonneg hG (hm i).le
    | cons o l ih =>
      intro hl i j
      have hl' : OwnPlay c G l := fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')
      have ih := ih hl' i j
      obtain ⟨g, hg, rfl⟩ := hl o (List.mem_cons_self ..)
      have ha := h l hl' g j
      rw [got_own, got_own, add_div, add_div]
      have pj : 0 ≤ (if w (own c g :: l) = j then g j else 0) / m j :=
        div_nonneg (by split_ifs; exacts [(hg j).1, le_rfl]) (hm j).le
      by_cases hi : w (own c g :: l) = i
      · rw [hi] at ha
        rw [ite_eq_left hi]
        have h2 := div_le_div_of_nonneg_right (hg i).2 (hm i).le
        linarith
      · rw [ite_eq_right hi, zero_div, add_zero]
        linarith

/-! ### Steady plays -/

/-- how often a person is helped in a play of `n` equal choices.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `w`: the way to help
* `o`: the offer, the same in all choices
* `n`: the number of choices
* `j`: the person

The result is a number. -/
def times (w : List (Offer P P) → P) (o : Offer P P) (n : ℕ) (j : P) : ℕ :=
  #{t ∈ range n | w (List.replicate (t + 1) o) = j}

/-- in each choice exactly one person is helped.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `w`: the way to help
* `o`: the offer, the same in all choices
* `n`: the number of choices

The result is the equation. -/
theorem times_sum [Fintype P] (w : List (Offer P P) → P) (o : Offer P P) (n : ℕ) :
    ∑ j, times w o n j = n := by
  have := card_eq_sum_card_fiberwise (f := fun t => w (List.replicate (t + 1) o)) (s := range n)
    (t := univ) fun _ _ => mem_univ _
  rw [card_range] at this
  exact this.symm

/-- if all choices are equal, a person gets their gain as often as they are helped.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `w`: the way to help
* `c`: the chance of each person in the lot
* `g`: the gain of each person if they are helped
* `j`: the person
* `n`: the number of choices

The result is the equation. -/
theorem got_steady (w : List (Offer P P) → P) (c g : P → ℝ) (j : P) : ∀ n,
    got w (List.replicate n (own c g)) j = times w (own c g) n j * g j
  | 0 => by simp [got, times]
  | n + 1 => by
    rw [List.replicate_succ, got_own, got_steady w c g j n, times, times, range_add_one,
      filter_insert]
    rw [← List.replicate_succ]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
      push_cast
      ring
    · ring

/-- what is due after `n` equal choices.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot
* `g`: the gain of each person if they are helped
* `j`: the person
* `n`: the number of choices

The result is the equation. -/
theorem due_steady [Fintype P] (c g : P → ℝ) (j : P) : ∀ n,
    due (List.replicate n (own c g)) j = n * (c j * g j)
  | 0 => by simp [due]
  | n + 1 => by
    rw [List.replicate_succ, due_own, due_steady c g j n]
    push_cast
    ring

/-- a play of equal choices is a play in which each action helps one person.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `c`: the chance of each person in the lot (implicit)
* `g`: the gain of each person if they are helped (implicit)
* `G`: the greatest gain in one choice (implicit)
* `hg`: `∀ (k : P), 0 ≤ g k ∧ g k ≤ G`
* `n`: the number of choices

The result is this statement. -/
theorem steady_ownPlay {c g : P → ℝ} {G : ℝ} (hg : ∀ k, 0 ≤ g k ∧ g k ≤ G) (n : ℕ) :
    OwnPlay c G (List.replicate n (own c g)) := fun _ ho => ⟨g, hg, List.eq_of_mem_replicate ho⟩

/-- **the totals stay close**: in every play in which each action helps one person, any two totals,
counted per `m j`, differ by at most `D`.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `c`: the chance of each person in the lot
* `m`: by what the total of each person is divided
* `G`: the greatest gain in one choice
* `D`: the bound for the difference of two totals
* `w`: the way to help

The result is a statement on the way to help. -/
def Close (c m : P → ℝ) (G D : ℝ) (w : List (Offer P P) → P) : Prop :=
  ∀ l, OwnPlay c G l → ∀ i j, got w l i / m i ≤ got w l j / m j + D

/-- **everybody gets a share**: in every play in which each action helps one person, everybody gets
at least the part `θ` of what is due, up to the constant `C`.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot
* `G`: the greatest gain in one choice
* `θ`: the part of what is due that is to be reached
* `C`: a constant
* `w`: the way to help

The result is a statement on the way to help. -/
def Shares [Fintype P] (c : P → ℝ) (G θ C : ℝ) (w : List (Offer P P) → P) : Prop :=
  ∀ l, OwnPlay c G l → ∀ j, θ * due l j - C ≤ got w l j

/-- the way with the record of `Ledger.lean` gives shares, with any `θ < 1`.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `c`: the chance of each person in the lot (implicit)
* `hc`: `IsLaw c`
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `hG`: `0 < G`
* `h1`: `θ < 1`

The result is this statement. -/
theorem ledger_shares [Fintype P] [Nonempty P] {c : P → ℝ} (hc : IsLaw c) {G θ : ℝ} (hG : 0 < G)
    (h1 : θ < 1) :
    Shares c G θ (G * Real.log (Fintype.card P) / (2 * (1 - θ)))
      (ledger (2 * (1 - θ) / G) θ) :=
  fun _ hl j => ledger_share hG h1 (fun o ho => by
    obtain ⟨g, hg, rfl⟩ := hl o ho
    exact own_within hc hg) j

/-- if the one who has got least is always helped, the totals stay close.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Finite P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `c`: the chance of each person in the lot (implicit)
* `m`: by what the total of each person is divided (implicit)
* `μ`: a lower bound for all `m j` (implicit)
* `hμ`: `0 < μ`
* `hm`: `∀ (j : P), μ ≤ m j`
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 ≤ G`

The result is this statement. -/
theorem leastFirst_isClose [Finite P] [Nonempty P] {c m : P → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hm : ∀ j, μ ≤ m j) {G : ℝ} (hG : 0 ≤ G) : Close c m G (G / μ) (leastFirst m) :=
  fun _ hl i j => (leastFirst_close (fun j => hμ.trans_le (hm j)) hG hl i j).trans
    (add_le_add_right (div_le_div_of_nonneg_left hG hμ (hm i)) _)

/-- **where the totals stay close, everybody ends near the same level.** The gains are the same in
all choices. The level is the number of choices divided by `∑_k (m_k/g_k)`.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `m`: by what the total of each person is divided (implicit)
* `g`: the gain of each person if they are helped (implicit)
* `hm`: `∀ (j : P), 0 < m j`
* `G`: the greatest gain in one choice (implicit)
* `D`: the bound for the difference of two totals (implicit)
* `hg`: `∀ (k : P), 0 < g k ∧ g k ≤ G`
* `w`: the way to help (implicit)
* `hw`: `Close c m G D w`
* `n`: the number of choices
* `j`: the person

The result is the bound for the distance to this level. -/
theorem close_level [Fintype P] {c m g : P → ℝ} (hm : ∀ j, 0 < m j) {G D : ℝ}
    (hg : ∀ k, 0 < g k ∧ g k ≤ G) {w : List (Offer P P) → P} (hw : Close c m G D w) (n : ℕ)
    (j : P) :
    |got w (List.replicate n (own c g)) j / m j - n / ∑ k, m k / g k| ≤ D := by
  have hl := steady_ownPlay (c := c) (fun k => ⟨(hg k).1.le, (hg k).2⟩) n
  set T := got w (List.replicate n (own c g)) with hT
  have S0 : 0 < ∑ k, m k / g k :=
    sum_pos (fun k _ => div_pos (hm k) (hg k).1) ⟨j, mem_univ j⟩
  have hn : (n : ℝ) = ∑ k, T k / m k * (m k / g k) := by
    rw [← times_sum w (own c g) n]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [hT, got_steady]
    have h1 := (hm k).ne'
    have h2 := (hg k).1.ne'
    field_simp
  have up : (n : ℝ) ≤ (T j / m j + D) * ∑ k, m k / g k := by
    rw [hn, mul_sum]
    exact sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hw _ hl k j) (div_pos (hm k) (hg k).1).le
  have down : (T j / m j - D) * ∑ k, m k / g k ≤ n := by
    rw [hn, mul_sum]
    refine sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right ?_ (div_pos (hm k) (hg k).1).le
    have := hw _ hl j k
    linarith
  rw [abs_le]
  constructor
  · have := (div_le_iff₀ S0).2 up
    linarith
  · have := (le_div_iff₀ S0).2 down
    linarith

/-- **a person with small gains holds all others down.** Nobody can get much more than person `i`
would get if person `i` were helped in every choice.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `m`: by what the total of each person is divided (implicit)
* `g`: the gain of each person if they are helped (implicit)
* `hm`: `∀ (j : P), 0 < m j`
* `G`: the greatest gain in one choice (implicit)
* `D`: the bound for the difference of two totals (implicit)
* `hg`: `∀ (k : P), 0 ≤ g k ∧ g k ≤ G`
* `w`: the way to help (implicit)
* `hw`: `Close c m G D w`
* `n`: the number of choices
* `i`: the person who holds the others down
* `j`: any person

The result is the inequality. -/
theorem close_held_down [Fintype P] {c m g : P → ℝ} (hm : ∀ j, 0 < m j) {G D : ℝ}
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ G) {w : List (Offer P P) → P} (hw : Close c m G D w) (n : ℕ)
    (i j : P) : got w (List.replicate n (own c g)) j / m j ≤ n * g i / m i + D := by
  have h := hw _ (steady_ownPlay (c := c) hg n) j i
  have h1 : times w (own c g) n i ≤ n := by
    have := single_le_sum (f := fun j => times w (own c g) n j) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
    rwa [times_sum] at this
  have h2 : got w (List.replicate n (own c g)) i ≤ n * g i := by
    rw [got_steady]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (hg i).1
  have h3 := div_le_div_of_nonneg_right h2 (hm i).le
  linarith

/-- **no way to help keeps the totals close and gives everybody a share.** For the proof one person
has small gains.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `m`: by what the total of each person is divided (implicit)
* `hm`: `∀ (j : P), 0 < m j`
* `i`: the person with small gains (implicit)
* `j`: another person (implicit)
* `hij`: `i ≠ j`
* `hj`: `0 < c j`
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `C`: a constant (implicit)
* `D`: the bound for the difference of two totals (implicit)
* `hG`: `0 < G`
* `hθ`: `0 < θ`
* `w`: the way to help

The result is that not both statements hold. -/
theorem not_close_and_shares [Fintype P] {c m : P → ℝ} (hm : ∀ j, 0 < m j) {i j : P} (hij : i ≠ j)
    (hj : 0 < c j) {G θ C D : ℝ} (hG : 0 < G) (hθ : 0 < θ) (w : List (Offer P P) → P) :
    ¬ (Close c m G D w ∧ Shares c G θ C w) := by
  rintro ⟨h1, h2⟩
  set s := θ * (c j * G) / m j with hs
  have s0 : 0 < s := div_pos (mul_pos hθ (mul_pos hj hG)) (hm j)
  set ε := min G (s * m i / 2) with hε
  have ε0 : 0 < ε := lt_min hG (div_pos (mul_pos s0 (hm i)) two_pos)
  have hg : ∀ k, 0 ≤ (if k = i then ε else G) ∧ (if k = i then ε else G) ≤ G := fun k => by
    split_ifs
    · exact ⟨ε0.le, min_le_left _ _⟩
    · exact ⟨hG.le, le_rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((D + C / m j) / (s / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  have a1 := close_held_down (c := c) hm hg h1 n i j
  have a2 := h2 _ (steady_ownPlay (c := c) hg n) j
  rw [due_steady] at a2
  simp only [ite_true, ite_eq_right (Ne.symm hij)] at a1 a2
  have a3 := div_le_div_of_nonneg_right a2 (hm j).le
  have a4 : (θ * (n * (c j * G)) - C) / m j = n * s - C / m j := by rw [hs]; ring
  have a5 : (n : ℝ) * ε / m i ≤ n * (s / 2) := by
    rw [div_le_iff₀ (hm i)]
    calc (n : ℝ) * ε ≤ n * (s * m i / 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)
      _ = n * (s / 2) * m i := by ring
  rw [a4] at a3
  linarith

/-- **where the totals stay close, who reports small gains is helped in nearly all choices.** The
sum that is subtracted gets small compared with `n` if the gain `g i` is small and `n` is large.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `m`: by what the total of each person is divided (implicit)
* `g`: the gain of each person if they are helped (implicit)
* `hm`: `∀ (j : P), 0 < m j`
* `G`: the greatest gain in one choice (implicit)
* `D`: the bound for the difference of two totals (implicit)
* `hg`: `∀ (k : P), 0 < g k ∧ g k ≤ G`
* `w`: the way to help (implicit)
* `hw`: `Close c m G D w`
* `n`: the number of choices
* `i`: the person who reports small gains

The result is a lower bound for the number of choices in which person `i` is helped. -/
theorem close_takeOver [Fintype P] {c m g : P → ℝ} (hm : ∀ j, 0 < m j) {G D : ℝ}
    (hg : ∀ k, 0 < g k ∧ g k ≤ G) {w : List (Offer P P) → P} (hw : Close c m G D w) (n : ℕ)
    (i : P) : n - ∑ j ∈ univ.erase i, m j / g j * (n * g i / m i + D) ≤
      (times w (own c g) n i : ℝ) := by
  have h : ∀ j ∈ univ.erase i, (times w (own c g) n j : ℝ) ≤
      m j / g j * (n * g i / m i + D) := fun j _ => by
    have h1 := close_held_down (c := c) hm (fun k => ⟨(hg k).1.le, (hg k).2⟩) hw n i j
    rw [got_steady] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos (hm j) (hg j).1).le
    have h3 : m j / g j * ((times w (own c g) n j : ℝ) * g j / m j) = times w (own c g) n j := by
      have e1 := (hm j).ne'
      have e2 := (hg j).1.ne'
      field_simp
    rwa [h3] at h2
  have h1 : (n : ℝ) = times w (own c g) n i + ∑ j ∈ univ.erase i, (times w (own c g) n j : ℝ) := by
    rw [add_sum_erase univ (fun j => (times w (own c g) n j : ℝ)) (mem_univ i)]
    exact_mod_cast (times_sum w (own c g) n).symm
  have h2 := sum_le_sum h
  linarith

/-- **where everybody gets a share, nobody can take over.** Whatever gains person `i` reports, they
are helped in at most about the part `1 − θ(1 − c_i)` of the choices.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `g`: the gain of each person if they are helped (implicit)
* `hc`: `IsLaw c`
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `C`: a constant (implicit)
* `hg`: `∀ (k : P), 0 < g k ∧ g k ≤ G`
* `w`: the way to help (implicit)
* `hw`: `Shares c G θ C w`
* `n`: the number of choices
* `i`: a person

The result is an upper bound for the number of choices in which person `i` is helped. -/
theorem shares_no_takeOver [Fintype P] {c g : P → ℝ} (hc : IsLaw c) {G θ C : ℝ}
    (hg : ∀ k, 0 < g k ∧ g k ≤ G) {w : List (Offer P P) → P} (hw : Shares c G θ C w) (n : ℕ)
    (i : P) : (times w (own c g) n i : ℝ) ≤
      n * (1 - θ * (1 - c i)) + ∑ j ∈ univ.erase i, C / g j := by
  have hl := steady_ownPlay (c := c) (fun k => ⟨(hg k).1.le, (hg k).2⟩) n
  have h : ∀ j ∈ univ.erase i, θ * n * c j - C / g j ≤ (times w (own c g) n j : ℝ) := fun j _ => by
    have h1 := hw _ hl j
    rw [due_steady, got_steady] at h1
    have h2 := div_le_div_of_nonneg_right h1 (hg j).1.le
    have e2 := (hg j).1.ne'
    rw [mul_div_assoc, div_self e2, mul_one] at h2
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have h1 : (n : ℝ) = times w (own c g) n i + ∑ j ∈ univ.erase i, (times w (own c g) n j : ℝ) := by
    rw [add_sum_erase univ (fun j => (times w (own c g) n j : ℝ)) (mem_univ i)]
    exact_mod_cast (times_sum w (own c g) n).symm
  have h2 := sum_le_sum h
  rw [sum_sub_distrib, ← mul_sum] at h2
  have h3 : ∑ j ∈ univ.erase i, c j = 1 - c i := by
    rw [← hc.2, ← add_sum_erase univ c (mem_univ i)]
    ring
  rw [h3] at h2
  linarith

/-- the way ignores the gains: whom it helps depends only on the number of choices so far. Taking
turns by a fixed plan is an example.

* `P`: the persons (implicit)
* `w`: the way to help

The result is a statement on the way to help. -/
def Blind (w : List (Offer P P) → P) : Prop := ∀ l l' : List (Offer P P), l.length = l'.length →
  w l = w l'

/-- **a way that ignores the gains does not keep the totals close.** The gains can belong to the
person who is helped most often.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `m`: by what the total of each person is divided (implicit)
* `hm`: `∀ (j : P), 0 < m j`
* `i`: a person (implicit)
* `j`: another person (implicit)
* `hij`: `i ≠ j`
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 < G`
* `w`: the way to help (implicit)
* `hw`: `Blind w`
* `D`: the bound for the difference of two totals

The result is that the statement `Close` is false for every `D`. -/
theorem blind_not_close [Fintype P] {c m : P → ℝ} (hm : ∀ j, 0 < m j) {i j : P} (hij : i ≠ j)
    {G : ℝ} (hG : 0 < G) {w : List (Offer P P) → P} (hw : Blind w) (D : ℝ) :
    ¬ Close c m G D w := by
  intro h
  have N0 : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, m k ≤ M := ⟨∑ k, m k, fun k =>
    single_le_sum (fun k _ => (hm k).le) (mem_univ k)⟩
  have M0 : 0 < M := (hm i).trans_le (hM i)
  obtain ⟨n, hn⟩ := exists_nat_gt (D * M * Fintype.card P / G)
  rw [div_lt_iff₀ hG] at hn
  -- the times at which each person is helped do not depend on the gains
  have same : ∀ o o' : Offer P P, ∀ k, times w o n k = times w o' n k := fun o o' k => by
    unfold times
    exact congrArg card (filter_congr fun t _ => by
      rw [hw (List.replicate (t + 1) o) (List.replicate (t + 1) o') (by simp)])
  -- somebody is helped in at least the mean number of choices
  obtain ⟨a, -, ha⟩ : ∃ a ∈ (univ : Finset P), (n : ℝ) / Fintype.card P ≤
      times w (own c fun _ => 0) n a := by
    refine exists_le_of_sum_le ⟨i, mem_univ i⟩ ?_
    rw [sum_const, nsmul_eq_mul, card_univ, mul_div_cancel₀ _ N0.ne']
    exact_mod_cast (times_sum w (own c fun _ => 0) n).symm.le
  obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
    by_cases hia : i = a
    · exact ⟨j, fun e => hij (hia.trans e.symm)⟩
    · exact ⟨i, hia⟩
  have hg : ∀ k, 0 ≤ (if k = a then G else 0) ∧ (if k = a then G else 0) ≤ G := fun k => by
    split_ifs
    · exact ⟨hG.le, le_rfl⟩
    · exact ⟨le_rfl, hG.le⟩
  have h1 := h _ (steady_ownPlay (c := c) hg n) a b
  rw [got_steady, got_steady, same _ (own c fun _ => 0), ite_eq_right hb] at h1
  simp only [ite_true, mul_zero, zero_div, zero_add] at h1
  rw [div_le_iff₀ (hm a)] at h1
  have D0 : 0 ≤ D := by
    have := h [] (ownPlay_nil c G) a a
    simpa [got] using this
  have h2 : (n : ℝ) / Fintype.card P * G ≤ D * M :=
    (mul_le_mul_of_nonneg_right ha hG.le).trans (h1.trans (mul_le_mul_of_nonneg_left (hM a) D0))
  rw [div_mul_eq_mul_div, div_le_iff₀ N0] at h2
  linarith

/-- **a way that ignores the gains does not give everybody a share.** In each choice the gains can
belong to those who are not helped.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `hc`: `∀ (k : P), 0 ≤ c k`
* `i`: a person (implicit)
* `j`: another person (implicit)
* `hij`: `i ≠ j`
* `hi`: `0 < c i`
* `hj`: `0 < c j`
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 < G`
* `θ`: the part of what is due that is to be reached (implicit)
* `hθ`: `0 < θ`
* `w`: the way to help (implicit)
* `hw`: `Blind w`
* `C`: a constant

The result is that the statement `Shares` is false for every `θ > 0` and every `C`. -/
theorem blind_no_shares [Fintype P] {c : P → ℝ} (hc : ∀ k, 0 ≤ c k) {i j : P} (hij : i ≠ j)
    (hi : 0 < c i) (hj : 0 < c j) {G : ℝ} (hG : 0 < G) {θ : ℝ} (hθ : 0 < θ)
    {w : List (Offer P P) → P} (hw : Blind w) (C : ℝ) : ¬ Shares c G θ C w := by
  intro h
  have key : ∀ n : ℕ, ∃ l, OwnPlay c G l ∧ l.length = n ∧ (∀ k, got w l k = 0) ∧
      n * (min (c i) (c j) * G) ≤ due l i + due l j := by
    intro n
    induction n with
    | zero => exact ⟨[], ownPlay_nil c G, rfl, fun _ => rfl, by simp [due]⟩
    | succ n ih =>
      obtain ⟨l, hl, hln, h0, h1⟩ := ih
      obtain ⟨a, ha⟩ : ∃ a, a = w (own c (fun _ => 0) :: l) := ⟨_, rfl⟩
      have ha' : w (own c (fun k => if k = a then 0 else G) :: l) = a := by
        rw [ha]
        exact hw _ _ (by simp)
      refine ⟨own c (fun k => if k = a then 0 else G) :: l, hl.cons fun k => ?_, by
        rw [List.length_cons, hln], fun k => ?_, ?_⟩
      · split_ifs
        · exact ⟨le_rfl, hG.le⟩
        · exact ⟨hG.le, le_rfl⟩
      · rw [got_own, ha', h0 k, zero_add]
        by_cases hk : a = k
        · rw [ite_eq_left hk, ite_eq_left hk.symm]
        · rw [ite_eq_right hk]
      · rw [due_own, due_own]
        have m1 := mul_le_mul_of_nonneg_right (min_le_left (c i) (c j)) hG.le
        have m2 := mul_le_mul_of_nonneg_right (min_le_right (c i) (c j)) hG.le
        have p1 : 0 ≤ c i * (if i = a then 0 else G) :=
          mul_nonneg (hc i) (by split_ifs; exacts [le_rfl, hG.le])
        have p2 : 0 ≤ c j * (if j = a then 0 else G) :=
          mul_nonneg (hc j) (by split_ifs; exacts [le_rfl, hG.le])
        have : min (c i) (c j) * G ≤ c i * (if i = a then 0 else G) +
            c j * (if j = a then 0 else G) := by
          by_cases hia : i = a
          · have hja : j ≠ a := fun e => hij (hia.trans e.symm)
            rw [ite_eq_right hja]
            linarith
          · rw [ite_eq_right hia]
            linarith
        push_cast
        linarith
  have K0 : 0 < θ * (min (c i) (c j) * G) := mul_pos hθ (mul_pos (lt_min hi hj) hG)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / (θ * (min (c i) (c j) * G)))
  rw [div_lt_iff₀ K0] at hn
  obtain ⟨l, hl, -, h0, h1⟩ := key n
  have a1 := h l hl i
  have a2 := h l hl j
  rw [h0] at a1 a2
  have a3 := mul_le_mul_of_nonneg_left h1 hθ.le
  have a4 : θ * (n * (min (c i) (c j) * G)) = n * (θ * (min (c i) (c j) * G)) := by ring
  rw [a4, mul_add] at a3
  linarith

end SafeAgents.Ledger
