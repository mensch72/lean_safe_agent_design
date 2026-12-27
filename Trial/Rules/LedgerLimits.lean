import Trial.Rules.Ledger

/-!
# Without a lot somebody can lack an amount of the order `√n`

`Ledger.lean` has a way to help that draws no lot and with which nobody lacks more than
`G √(n ln N / 2)` after `n` choices. Here is the other side. In the plays of this file each action helps one
person: the action `k` gives person `k` the gain `g k` and nobody else anything, and the lot helps
person `k` with the chance `c k` (`own c g`).

* `loss_needed`: whatever way to help the robot follows, if it draws no lot, there is for every `n`
  a play of at most `n` choices after which somebody has got at least `κ²/(17 N) · G √n` less than
  what is due. Here `κ` is a number such that two persons have at least the chance `κ`.
* `no_full_share`: so no bound for the loss holds for plays of every length.

The idea of the proof: let `D_k` be the shortfalls. Offer the gains `g_k = (G/2)/(1 + 2λD_k)`, so
that who lacks more is offered less. Then the sum `∑_k (D_k + λ D_k²)` rises in every choice,
whoever is helped (`parts_grow`). If all shortfalls stayed small, this sum could not get large.
-/

namespace SafeAgents.Ledger

open Finset

variable {P : Type} [DecidableEq P]

/-- **a choice in which each action helps one person.** The action `k` gives person `k` the gain `g
k` and nobody else anything. The lot helps person `k` with the chance `c k`.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `c`: the chance of each person in the lot
* `g`: the gain of each person if they are helped

The result is an offer whose actions are the persons. -/
def own (c g : P → ℝ) : Offer P P where
  lot := c
  gain a j := if a = j then g j else 0

/-- a play in which each action helps one person, always with the same chances of the lot and with
gains between `0` and `G`.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `c`: the chance of each person in the lot
* `G`: the greatest gain in one choice
* `l`: the offers of the play so far, the newest first

The result is a statement on the list of offers. -/
def OwnPlay (c : P → ℝ) (G : ℝ) (l : List (Offer P P)) : Prop :=
  ∀ o ∈ l, ∃ g : P → ℝ, (∀ k, 0 ≤ g k ∧ g k ≤ G) ∧ o = own c g

/-- the play without a choice is such a play.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `c`: the chance of each person in the lot
* `G`: the greatest gain in one choice

The result is this statement. -/
theorem ownPlay_nil (c : P → ℝ) (G : ℝ) : OwnPlay c G [] := fun _ h => absurd h (by simp)

/-- one more choice of this kind gives such a play, too.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `c`: the chance of each person in the lot (implicit)
* `g`: the gain of each person if they are helped (implicit)
* `G`: the greatest gain in one choice (implicit)
* `l`: the offers of the play so far, the newest first (implicit)
* `h`: `OwnPlay c G l`
* `hg`: `∀ (k : P), 0 ≤ g k ∧ g k ≤ G`

The result is this statement. -/
theorem OwnPlay.cons {c g : P → ℝ} {G : ℝ} {l : List (Offer P P)} (h : OwnPlay c G l)
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ G) : OwnPlay c G (own c g :: l) := fun o ho => by
  rcases List.mem_cons.1 ho with rfl | ho
  · exact ⟨g, hg, rfl⟩
  · exact h o ho

/-- one more choice adds the gain for the one who is helped.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `w`: the way to help
* `c`: the chance of each person in the lot
* `g`: the gain of each person if they are helped
* `l`: the offers of the play so far, the newest first
* `j`: the person

The result is the equation. -/
theorem got_own (w : List (Offer P P) → P) (c g : P → ℝ) (l : List (Offer P P)) (j : P) :
    got w (own c g :: l) j = got w l j + if w (own c g :: l) = j then g j else 0 := rfl

variable [Fintype P]

/-- the lot gives person `j` on average the chance times the gain.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot
* `g`: the gain of each person if they are helped
* `j`: the person

The result is the equation. -/
theorem own_mean (c g : P → ℝ) (j : P) : (own c g).mean j = c j * g j := by
  simp [Offer.mean, own]

/-- such an offer meets the conditions of `Offer.Within`.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `g`: the gain of each person if they are helped (implicit)
* `hc`: `IsLaw c`
* `G`: the greatest gain in one choice (implicit)
* `hg`: `∀ (k : P), 0 ≤ g k ∧ g k ≤ G`

The result is this statement. -/
theorem own_within {c g : P → ℝ} (hc : IsLaw c) {G : ℝ} (hg : ∀ k, 0 ≤ g k ∧ g k ≤ G) :
    (own c g).Within G where
  law := hc
  nonneg a j := by
    unfold own
    dsimp only
    split_ifs
    · exact (hg j).1
    · exact le_rfl
  le a j := by
    unfold own
    dsimp only
    split_ifs
    · exact (hg j).2
    · exact (hg j).1.trans (hg j).2

/-- one more choice adds the chance times the gain to what is due.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot
* `g`: the gain of each person if they are helped
* `l`: the offers of the play so far, the newest first
* `j`: the person

The result is the equation. -/
theorem due_own (c g : P → ℝ) (l : List (Offer P P)) (j : P) :
    due (own c g :: l) j = due l j + c j * g j := by
  show due l j + (own c g).mean j = _
  rw [own_mean]

/-- by how much the shortfall of person `j` rises in a choice in which person `a` is helped.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `c`: the chance of each person in the lot
* `g`: the gain of each person if they are helped
* `a`: the person who is helped
* `j`: the person whose shortfall is asked for

The result is a number, below 0 if the person gets more than the mean. -/
def shift (c g : P → ℝ) (a j : P) : ℝ := c j * g j - if a = j then g j else 0

/-- the change of all shortfalls together: the mean gain of the lot minus the gain that is given.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot
* `g`: the gain of each person if they are helped
* `a`: the person who is helped

The result is the equation. -/
theorem shift_sum (c g : P → ℝ) (a : P) : ∑ j, shift c g a j = ∑ j, c j * g j - g a := by
  simp [shift, sum_sub_distrib]

/-- a person's part of the sum is at most a little more than the bound for the shortfall.

* `lam`: how much the squares of the shortfalls count (implicit)
* `r`: a bound for how far somebody is ahead (implicit)
* `B`: the bound for what somebody lacks (implicit)
* `x`: the shortfall of a person (implicit)
* `l0`: `0 < lam`
* `lr`: `lam * r = 1 / 4`
* `lB`: `lam * B ≤ 1 / 16`
* `B0`: `0 ≤ B`
* `h1`: `-(2 * r) ≤ x`
* `h2`: `x ≤ B`

The result is the inequality. -/
theorem part_le {lam r B x : ℝ} (l0 : 0 < lam) (lr : lam * r = 1 / 4) (lB : lam * B ≤ 1 / 16)
    (B0 : 0 ≤ B) (h1 : -(2 * r) ≤ x) (h2 : x ≤ B) : x + lam * x ^ 2 ≤ 17 / 16 * B := by
  have e0 := mul_le_mul_of_nonneg_left h1 l0.le
  have e1 : 0 ≤ 1 + lam * (B + x) := by nlinarith [mul_nonneg l0.le B0]
  have e2 := mul_nonneg (sub_nonneg.2 h2) e1
  nlinarith [mul_le_mul_of_nonneg_right lB B0]

/-- if no shortfall is large and the sum is not negative, nobody is far ahead either.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `lam`: how much the squares of the shortfalls count (implicit)
* `r`: a bound for how far somebody is ahead (implicit)
* `B`: the bound for what somebody lacks (implicit)
* `l0`: `0 < lam`
* `lr`: `lam * r = 1 / 4`
* `lB`: `lam * B ≤ 1 / 16`
* `B0`: `0 < B`
* `rB`: `4 * ↑(Fintype.card P) * B ≤ r`
* `D`: the shortfall of each person (implicit)
* `low`: `∀ (k : P), -(2 * r) ≤ D k`
* `up`: `∀ (k : P), D k ≤ B`
* `sum`: `0 ≤ ∑ k, (D k + lam * D k ^ 2)`
* `k`: a person

The result is the inequality. -/
theorem parts_low {lam r B : ℝ} (l0 : 0 < lam) (lr : lam * r = 1 / 4) (lB : lam * B ≤ 1 / 16)
    (B0 : 0 < B) (rB : 4 * Fintype.card P * B ≤ r) {D : P → ℝ} (low : ∀ k, -(2 * r) ≤ D k)
    (up : ∀ k, D k ≤ B) (sum : 0 ≤ ∑ k, (D k + lam * D k ^ 2)) (k : P) : -r ≤ D k := by
  by_contra hk
  have N1 : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) rB
  have neg : D k < 0 := (not_le.1 hk).trans (by linarith)
  have h1 := add_sum_erase univ (fun k => D k + lam * D k ^ 2) (mem_univ k)
  have h2 : ∑ x ∈ univ.erase k, (D x + lam * D x ^ 2) ≤ Fintype.card P * (17 / 16 * B) := by
    refine (sum_le_sum fun x _ => part_le l0 lr lB B0.le (low x) (up x)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_le_univ _
  have h3 := mul_le_mul_of_nonneg_left (low k) l0.le
  have h4 : 0 ≤ -(D k) * (1 / 2 + lam * D k) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h5 := mul_pos N1 B0
  have h6 : D k + lam * D k ^ 2 ≤ D k / 2 := by nlinarith
  have h7 := not_le.1 hk
  linarith

/-- **there are gains with which the sum `∑_k (D_k + λ D_k²)` rises, whoever is helped.** Who lacks
more is offered less.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `hc`: `IsLaw c`
* `κ`: a chance that at least two persons have (implicit)
* `h0`: `0 < κ`
* `other`: `∀ (a : P), ∃ k, k ≠ a ∧ κ ≤ c k`
* `G`: the greatest gain in one choice (implicit)
* `lam`: how much the squares of the shortfalls count (implicit)
* `r`: a bound for how far somebody is ahead (implicit)
* `B`: the bound for what somebody lacks (implicit)
* `hG`: `0 < G`
* `l0`: `0 < lam`
* `lr`: `lam * r = 1 / 4`
* `lB`: `lam * B ≤ 1 / 16`
* `D`: the shortfall of each person (implicit)
* `low`: `∀ (k : P), -r ≤ D k`
* `up`: `∀ (k : P), D k ≤ B`

The result is the gains and the inequality for each person `a` who may be helped. -/
theorem parts_grow {c : P → ℝ} (hc : IsLaw c) {κ : ℝ} (h0 : 0 < κ)
    (other : ∀ a, ∃ k, k ≠ a ∧ κ ≤ c k) {G lam r B : ℝ} (hG : 0 < G) (l0 : 0 < lam)
    (lr : lam * r = 1 / 4) (lB : lam * B ≤ 1 / 16) {D : P → ℝ} (low : ∀ k, -r ≤ D k)
    (up : ∀ k, D k ≤ B) :
    ∃ g : P → ℝ, (∀ k, 0 ≤ g k ∧ g k ≤ G) ∧ ∀ a,
      ∑ k, (D k + lam * D k ^ 2) + lam * (κ * (G / 4)) ^ 2 ≤
        ∑ k, ((D k + shift c g a k) + lam * (D k + shift c g a k) ^ 2) := by
  have d1 : ∀ k, 1 / 2 ≤ 1 + 2 * lam * D k := fun k => by
    have := mul_le_mul_of_nonneg_left (low k) l0.le
    linarith
  have d2 : ∀ k, 1 + 2 * lam * D k ≤ 9 / 8 := fun k => by
    have := mul_le_mul_of_nonneg_left (up k) l0.le
    linarith
  obtain ⟨g, hg⟩ : ∃ g : P → ℝ, ∀ k, g k = G / 2 / (1 + 2 * lam * D k) := ⟨_, fun _ => rfl⟩
  have gd : ∀ k, g k * (1 + 2 * lam * D k) = G / 2 := fun k => by
    rw [hg k, div_mul_cancel₀]
    linarith [d1 k]
  have g1 : ∀ k, G / 4 ≤ g k := fun k => by
    rw [hg k, le_div_iff₀ (by linarith [d1 k])]
    nlinarith [d2 k]
  have g2 : ∀ k, g k ≤ G := fun k => by
    rw [hg k, div_le_iff₀ (by linarith [d1 k])]
    nlinarith [d1 k]
  refine ⟨g, fun k => ⟨by linarith [g1 k], g2 k⟩, fun a => ?_⟩
  have zero : ∑ k, shift c g a k * (1 + 2 * lam * D k) = 0 := by
    have : ∀ k, shift c g a k * (1 + 2 * lam * D k) =
        c k * (G / 2) - if a = k then G / 2 else 0 := fun k => by
      rw [shift, ← gd k]
      split_ifs <;> ring
    simp only [this, sum_sub_distrib, ← sum_mul, hc.2, sum_ite_eq, mem_univ, ite_true]
    ring
  have sq : (κ * (G / 4)) ^ 2 ≤ ∑ k, shift c g a k ^ 2 := by
    obtain ⟨k, hk, hk'⟩ := other a
    refine le_trans ?_ (single_le_sum (f := fun k => shift c g a k ^ 2) (fun k _ => sq_nonneg _)
      (mem_univ k))
    have : shift c g a k = c k * g k := by rw [shift, ite_eq_right (Ne.symm hk), sub_zero]
    rw [this]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hk' (g1 k) (by positivity)
      (h0.le.trans hk')) 2
  have grow : ∑ k, ((D k + shift c g a k) + lam * (D k + shift c g a k) ^ 2) =
      ∑ k, (D k + lam * D k ^ 2) + lam * ∑ k, shift c g a k ^ 2 := by
    have : ∀ k, (D k + shift c g a k) + lam * (D k + shift c g a k) ^ 2 =
        (D k + lam * D k ^ 2) + shift c g a k * (1 + 2 * lam * D k) + lam * shift c g a k ^ 2 :=
      fun k => by ring
    simp only [this, sum_add_distrib, zero, add_zero, ← mul_sum]
  rw [grow]
  exact add_le_add_right (mul_le_mul_of_nonneg_left sq l0.le) _

/-- if the shortfalls stayed bounded, there would be a play in which the sum rises in every choice.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `hc`: `IsLaw c`
* `κ`: a chance that at least two persons have (implicit)
* `h0`: `0 < κ`
* `other`: `∀ (a : P), ∃ k, k ≠ a ∧ κ ≤ c k`
* `G`: the greatest gain in one choice (implicit)
* `lam`: how much the squares of the shortfalls count (implicit)
* `r`: a bound for how far somebody is ahead (implicit)
* `B`: the bound for what somebody lacks (implicit)
* `hG`: `0 < G`
* `l0`: `0 < lam`
* `lr`: `lam * r = 1 / 4`
* `lB`: `lam * B ≤ 1 / 16`
* `B0`: `0 < B`
* `rB`: `4 * ↑(Fintype.card P) * B ≤ r`
* `rG`: `G ≤ r`
* `w`: the way to help
* `n`: the greatest number of choices (implicit)
* `hB`: `∀ (l : List (Offer P P)), OwnPlay c G l → l.length ≤ n → ∀ (k : P), due l k - B ≤ got w l
  k`
* `t`: the length of the play

The result is a play of each length `t` up to `n`, with a lower bound for the shortfalls and one for
the sum. -/
theorem play_grow {c : P → ℝ} (hc : IsLaw c) {κ : ℝ} (h0 : 0 < κ)
    (other : ∀ a, ∃ k, k ≠ a ∧ κ ≤ c k) {G lam r B : ℝ} (hG : 0 < G) (l0 : 0 < lam)
    (lr : lam * r = 1 / 4) (lB : lam * B ≤ 1 / 16) (B0 : 0 < B)
    (rB : 4 * Fintype.card P * B ≤ r) (rG : G ≤ r) (w : List (Offer P P) → P) {n : ℕ}
    (hB : ∀ l, OwnPlay c G l → l.length ≤ n → ∀ k, due l k - B ≤ got w l k) :
    ∀ t ≤ n, ∃ l, OwnPlay c G l ∧ l.length = t ∧ (∀ k, -r ≤ due l k - got w l k) ∧
      t * (lam * (κ * (G / 4)) ^ 2) ≤
        ∑ k, ((due l k - got w l k) + lam * (due l k - got w l k) ^ 2) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨[], ownPlay_nil c G, rfl, fun k => ?_, ?_⟩
    · simp only [due, got]
      linarith
    · simp [due, got]
  | succ t ih =>
    intro ht
    obtain ⟨l, hl, hln, low, sum⟩ := ih (by omega)
    obtain ⟨g, hg, grow⟩ := parts_grow hc h0 other hG l0 lr lB low fun k => by
      have := hB l hl (by omega) k
      linarith
    have hl' := hl.cons hg
    have new : ∀ k, due (own c g :: l) k - got w (own c g :: l) k =
        due l k - got w l k + shift c g (w (own c g :: l)) k := fun k => by
      rw [got_own, due_own, shift]
      ring
    have total : ((t + 1 : ℕ) : ℝ) * (lam * (κ * (G / 4)) ^ 2) ≤
        ∑ k, ((due (own c g :: l) k - got w (own c g :: l) k) +
          lam * (due (own c g :: l) k - got w (own c g :: l) k) ^ 2) := by
      have h1 := grow (w (own c g :: l))
      simp only [new]
      push_cast
      linarith
    refine ⟨own c g :: l, hl', by rw [List.length_cons, hln], ?_, total⟩
    refine parts_low l0 lr lB B0 rB (fun k => ?_) (fun k => ?_)
      (le_trans (by positivity) total)
    · rw [new k]
      have h1 : -G ≤ shift c g (w (own c g :: l)) k := by
        have h2 := mul_nonneg (hc.1 k) (hg k).1
        rw [shift]
        split_ifs
        · linarith [(hg k).2]
        · linarith
      linarith [low k]
    · have := hB _ hl' (by simp only [List.length_cons]; omega) k
      linarith

/-- **a bound `B` for what somebody can lack after at most `n` choices is at least of the order
`√n`**, here with squares on both sides.

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `hc`: `IsLaw c`
* `κ`: a chance that at least two persons have (implicit)
* `h0`: `0 < κ`
* `i`: a person with at least the chance `κ` (implicit)
* `j`: another person with at least the chance `κ` (implicit)
* `hij`: `i ≠ j`
* `hi`: `κ ≤ c i`
* `hj`: `κ ≤ c j`
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 < G`
* `w`: the way to help
* `n`: the greatest number of choices (implicit)
* `B`: the bound for what somebody lacks (implicit)
* `hB`: `∀ (l : List (Offer P P)), OwnPlay c G l → l.length ≤ n → ∀ (k : P), due l k - B ≤ got w l
  k`

The result is the inequality. -/
theorem loss_sq {c : P → ℝ} (hc : IsLaw c) {κ : ℝ} (h0 : 0 < κ) {i j : P} (hij : i ≠ j)
    (hi : κ ≤ c i) (hj : κ ≤ c j) {G : ℝ} (hG : 0 < G) (w : List (Offer P P) → P) {n : ℕ} {B : ℝ}
    (hB : ∀ l, OwnPlay c G l → l.length ≤ n → ∀ k, due l k - B ≤ got w l k) :
    κ ^ 3 * G ^ 2 * n ≤ 272 * (Fintype.card P * B) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero]
    positivity
  have other : ∀ a, ∃ k, k ≠ a ∧ κ ≤ c k := fun a => by
    by_cases h : i = a
    · exact ⟨j, fun h' => hij (h.trans h'.symm), hj⟩
    · exact ⟨i, h, hi⟩
  have κ1 : κ ≤ 1 := hi.trans (hc.2 ▸ single_le_sum (fun k _ => hc.1 k) (mem_univ i))
  -- after the first choice somebody lacks `κ G`
  have B1 : κ * G ≤ B := by
    obtain ⟨k, hk, hk'⟩ := other (w (own c (fun _ => G) :: []))
    have h := hB _ ((ownPlay_nil c G).cons (g := fun _ => G) fun _ => ⟨hG.le, le_rfl⟩)
      (by simp only [List.length_cons, List.length_nil]; omega) k
    rw [got_own, due_own, ite_eq_right (Ne.symm hk)] at h
    simp only [due, got] at h
    have := mul_le_mul_of_nonneg_right hk' hG.le
    linarith
  have N1 : (1 : ℝ) ≤ Fintype.card P := by
    have : 1 ≤ Fintype.card P := Fintype.card_pos_iff.2 ⟨i⟩
    exact_mod_cast this
  have B0 : 0 < B := (mul_pos h0 hG).trans_le B1
  generalize hN : (Fintype.card P : ℝ) = N at *
  have N0 : 0 < N := by linarith
  have h4 : 4 * N * B ≤ 4 * N * B / κ := by
    rw [le_div_iff₀ h0]
    exact mul_le_of_le_one_right (by positivity) κ1
  have h5 : G ≤ 4 * N * B / κ := by
    rw [le_div_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_right N1 B0.le]
  obtain ⟨l, hl, hln, low, sum⟩ := play_grow (lam := κ / (16 * N * B)) (r := 4 * N * B / κ) hc h0
    other hG (by positivity) (by field_simp; norm_num) (by
      have : κ / (16 * N * B) * B = κ / (16 * N) := by field_simp
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith) B0 (by rw [hN]; exact h4) h5 w hB n le_rfl
  have h1 : ∑ k, ((due l k - got w l k) + κ / (16 * N * B) * (due l k - got w l k) ^ 2) ≤
      N * (17 / 16 * B) := by
    have r0 : 0 ≤ 4 * N * B / κ := by positivity
    refine (sum_le_sum fun k _ => part_le (r := 4 * N * B / κ) (B := B) (by positivity)
      (by field_simp; norm_num) (by
        have : κ / (16 * N * B) * B = κ / (16 * N) := by field_simp
        rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith) B0.le (by linarith [low k]) (by
          have := hB l hl hln.le k
          linarith)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, hN]
  have h2 := sum.trans h1
  have h3 : (n : ℝ) * (κ / (16 * N * B) * (κ * (G / 4)) ^ 2) =
      κ ^ 3 * G ^ 2 * n / (256 * (N * B)) := by
    field_simp
    norm_num
  rw [h3, div_le_iff₀ (by positivity)] at h2
  nlinarith [h2]

/-- **without a lot, somebody can lack an amount of the order `√n` after `n` choices, whatever way
to help the robot follows.**

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `hc`: `IsLaw c`
* `κ`: a chance that at least two persons have (implicit)
* `h0`: `0 < κ`
* `i`: a person with at least the chance `κ` (implicit)
* `j`: another person with at least the chance `κ` (implicit)
* `hij`: `i ≠ j`
* `hi`: `κ ≤ c i`
* `hj`: `κ ≤ c j`
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 < G`
* `w`: the way to help
* `n`: the greatest number of choices

The result is a play, a person, and by how much they lack. -/
theorem loss_needed {c : P → ℝ} (hc : IsLaw c) {κ : ℝ} (h0 : 0 < κ) {i j : P} (hij : i ≠ j)
    (hi : κ ≤ c i) (hj : κ ≤ c j) {G : ℝ} (hG : 0 < G) (w : List (Offer P P) → P) (n : ℕ) :
    ∃ l, OwnPlay c G l ∧ l.length ≤ n ∧ ∃ k,
      got w l k ≤ due l k - κ ^ 2 / (17 * Fintype.card P) * G * √n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], ownPlay_nil c G, le_rfl, i, by simp [due, got]⟩
  by_contra hcon
  push Not at hcon
  have N1 : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have κ1 : κ ≤ 1 := hi.trans (hc.2 ▸ single_le_sum (fun k _ => hc.1 k) (mem_univ i))
  have h := loss_sq hc h0 hij hi hj hG w (n := n) fun l hl hln k => (hcon l hl hln k).le
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : 272 * ((Fintype.card P : ℝ) * (κ ^ 2 / (17 * Fintype.card P) * G * √n)) ^ 2 =
      272 / 289 * (κ ^ 4 * G ^ 2 * n) := by
    have : (Fintype.card P : ℝ) * (κ ^ 2 / (17 * Fintype.card P) * G * √n) =
        κ ^ 2 * G / 17 * √n := by field_simp
    rw [this, mul_pow, Real.sq_sqrt n0.le]
    ring
  rw [e] at h
  have p : 0 < κ ^ 3 * (G ^ 2 * n) := by positivity
  have q : κ ^ 4 * G ^ 2 * n ≤ κ ^ 3 * (G ^ 2 * n) := by
    have : κ ^ 4 * G ^ 2 * n = κ * (κ ^ 3 * (G ^ 2 * n)) := by ring
    rw [this]
    exact mul_le_of_le_one_left p.le κ1
  nlinarith

/-- **no way to help without a lot keeps what everybody lacks below a bound that holds for plays of
every length.**

* `P`: the persons (implicit)
* `[DecidableEq P]`: it can be decided whether two persons are the same
* `[Fintype P]`: finitely many persons
* `c`: the chance of each person in the lot (implicit)
* `hc`: `IsLaw c`
* `i`: a person with a positive chance (implicit)
* `j`: another person with a positive chance (implicit)
* `hij`: `i ≠ j`
* `hi`: `0 < c i`
* `hj`: `0 < c j`
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 < G`
* `w`: the way to help
* `C`: the proposed bound

The result is a play and a person who lacks more than `C`. -/
theorem no_full_share {c : P → ℝ} (hc : IsLaw c) {i j : P} (hij : i ≠ j) (hi : 0 < c i)
    (hj : 0 < c j) {G : ℝ} (hG : 0 < G) (w : List (Offer P P) → P) (C : ℝ) :
    ∃ l, OwnPlay c G l ∧ ∃ k, got w l k < due l k - C := by
  have N1 : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hκ := lt_min hi hj
  have hK : 0 < min (c i) (c j) ^ 2 / (17 * Fintype.card P) * G := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((|C| / (min (c i) (c j) ^ 2 / (17 * Fintype.card P) * G)) ^ 2)
  obtain ⟨l, hl, -, k, hk⟩ := loss_needed hc hκ hij (min_le_left _ _) (min_le_right _ _) hG w n
  refine ⟨l, hl, k, hk.trans_lt ?_⟩
  have h1 : |C| / (min (c i) (c j) ^ 2 / (17 * Fintype.card P) * G) < √n :=
    Real.lt_sqrt_of_sq_lt hn
  rw [div_lt_iff₀ hK] at h1
  have h2 := le_abs_self C
  linarith

end SafeAgents.Ledger
