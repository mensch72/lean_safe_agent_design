import Trial.Rules.RoughGrowsLeast

/-!
# If all moves of a situation take equally long, errors grow more slowly

`RoughGrowsLeast.lean` has the least bounds for the errors of power and long-term level if the moves
of a situation may take different times. Here all moves that the robot can bring about in a
situation take equally long (`EvenMoves`), as in a model with time steps. The time may differ from
situation to situation.

Two hierarchies have the same chances and times, and the values at their edges differ by at most
`ε₀` bits. In both the robot follows the soft rule. Let `g = evenPace m = max(1 + 2β, 2β/η − 1)`.

* `near_even`: with `n` moves left the long-term levels differ by at most `g^n ε₀` bits and the
  powers by at most `(1 + 2β/(g − 1) (g^n − 1)) ε₀` bits (`evenPower`).
* `evenBounds_two`: for `β ≤ η (1 + β)` both numbers are `(1 + 2β)^n ε₀`, and these are the least
  bounds, already for robots with two actions. The condition holds for all `η ≥ 1` and for all `β ≤
  η`.

`RoughEvenGrows.lean` shows that the bounds are the least ones for all positive numbers of the
metric.

## Why

If every move takes the time `D`, the discount is the same for all actions, and the long-term count
before the move is a function of the power and of the mean counts `q a` after the actions `a`. With
`t = β/η` it is

`2^(−ηP) stay(D) + e^(−ω_r D) (∑ q a^(1−t)) / (∑ q a^(−t))`

(`VL_even`). If each `q a` is wrong by at most `b` bits, the quotient is wrong by at most `(|1 − t|
+ t) b` bits (`tiltedMean_upto`), and this is `max(1, 2t − 1) b`. If the moves take different times,
the discount depends on the action, and the factor can come close to `1 + 2t` (`errors_grow`).
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

/-- If two numbers differ by at most `e` bits, their powers with the exponent `s` differ by at most
`|s| e` bits.

* `e`, `x`, `y`, `h`: two numbers that differ by at most `e` bits
* `hx`, `hy`: both are positive
* `s`: the exponent; it may be negative

The result is the closeness. -/
theorem Upto.rpow_any {e x y : ℝ} (h : Upto e x y) (hx : 0 < x) (hy : 0 < y) (s : ℝ) :
    Upto (|s| * e) (x ^ s) (y ^ s) := by
  rw [upto_iff (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _),
    Real.logb_rpow_eq_mul_logb_of_pos hx, Real.logb_rpow_eq_mul_logb_of_pos hy, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left ((upto_iff hx hy).1 h) (abs_nonneg _)

/-- If numerators differ by at most `e` bits and denominators by at most `d` bits, the quotients
differ by at most `e + d` bits.

* `e`, `x`, `y`, `h`: two numerators that differ by at most `e` bits
* `d`, `x'`, `y'`, `h'`: two denominators that differ by at most `d` bits
* `hx`, `hy`, `hx'`, `hy'`: all four numbers are positive

The result is the closeness. -/
theorem Upto.ratio {e d x y x' y' : ℝ} (h : Upto e x y) (h' : Upto d x' y') (hx : 0 < x)
    (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') : Upto (e + d) (x / x') (y / y') := by
  have h1 := h'.rpow_any hx' hy' (-1)
  rw [abs_neg, abs_one, one_mul, Real.rpow_neg_one, Real.rpow_neg_one] at h1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul h1 hx.le hy.le (inv_nonneg.2 hx'.le) (inv_nonneg.2 hy'.le)

/-- The mean of some positive numbers with weights in proportion to their power `−s`. For `s > 0`
small numbers count more.

* `A`, `t`: a finite set of labels
* `s`: the exponent of the weights
* `q`: the numbers whose mean is taken

The result is a number. -/
noncomputable def tiltedMean {A : Type} (t : Finset A) (s : ℝ) (q : A → ℝ) : ℝ :=
  (∑ a ∈ t, q a ^ (1 - s)) / ∑ a ∈ t, q a ^ (-s)

/-- **If each of the numbers is wrong by at most `b` bits, their mean with these weights is wrong by
at most `(|1 − s| + s) b` bits**, which is `max(1, 2s − 1) b`.

* `A`, `t`, `ht`: a finite set of labels that is not empty
* `s`, `hs`: the exponent of the weights; not negative
* `q`, `q'`, `hq`, `hq'`: two lists of positive numbers
* `b`, `h`: the numbers differ by at most `b` bits

The result is the closeness. -/
theorem tiltedMean_upto {A : Type} {t : Finset A} (ht : t.Nonempty) {s b : ℝ} (hs : 0 ≤ s)
    {q q' : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (h : ∀ a ∈ t, Upto b (q a) (q' a)) :
    Upto ((|1 - s| + s) * b) (tiltedMean t s q) (tiltedMean t s q') := by
  have pos : ∀ (r : A → ℝ) (x : ℝ), (∀ a ∈ t, 0 < r a) → 0 < ∑ a ∈ t, r a ^ x := fun r x hr =>
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hr a ha) _) ht
  have h1 := upto_sum t fun a ha => (h a ha).rpow_any (hq a ha) (hq' a ha) (1 - s)
  have h2 := upto_sum t fun a ha => (h a ha).rpow_any (hq a ha) (hq' a ha) (-s)
  rw [abs_neg, abs_of_nonneg hs] at h2
  rw [add_mul]
  exact h1.ratio h2 (pos _ _ hq) (pos _ _ hq') (pos _ _ hq) (pos _ _ hq')

/-- The chances of the soft rule, if an action is rated by the long-term level of a count: they are
in proportion to the power `−β/η` of the count.

* `A`, `t`: the actions the robot can take
* `β`, `η`: the softness of the rule and the exponent of the level
* `q`, `hq`: the count for each action; positive
* `a`, `ha`: one of the actions

The result is the equation. -/
theorem softRule_level {A : Type} {t : Finset A} {β η : ℝ} {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a : A} (ha : a ∈ t) : softRule t β (fun a => levelL η (q a)) a =
      q a ^ (-(β / η)) / ∑ a ∈ t, q a ^ (-(β / η)) := by
  have key : ∀ a ∈ t, (2 : ℝ) ^ (β * levelL η (q a)) = q a ^ (-(β / η)) := fun a ha => by
    rw [levelL, show β * (-(1 / η) * Real.logb 2 (q a)) = Real.logb 2 (q a) * (-(β / η)) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) (hq a ha)]
  simp only [softRule, ha, ite_true]
  rw [key a ha, sum_congr rfl key]

/-- What the soft rule makes of a sum `u + c q a`: `u` plus `c` times the mean of the counts with
these weights.

* `A`, `t`, `ht`: the actions the robot can take; there is at least one
* `β`, `η`: the softness of the rule and the exponent of the level
* `q`, `hq`: the count for each action; positive
* `u`, `c`: two numbers that do not depend on the action

The result is the equation. -/
theorem sum_softRule {A : Type} {t : Finset A} (ht : t.Nonempty) {β η : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (u c : ℝ) :
    ∑ a ∈ t, softRule t β (fun a => levelL η (q a)) a * (u + c * q a) =
      u + c * tiltedMean t (β / η) q := by
  have h0 : 0 < ∑ a ∈ t, q a ^ (-(β / η)) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have h1 : ∀ a ∈ t, softRule t β (fun a => levelL η (q a)) a * (u + c * q a) =
      (u * q a ^ (-(β / η)) + c * q a ^ (1 - β / η)) / ∑ a ∈ t, q a ^ (-(β / η)) := fun a ha => by
    rw [softRule_level hq ha, sub_eq_add_neg, Real.rpow_add (hq a ha), Real.rpow_one]
    ring
  rw [sum_congr rfl h1, ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, tiltedMean]
  field_simp

variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- **All moves that the robot can bring about in a situation take equally long.** The time may
differ from situation to situation.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `N`: the hierarchy

The result is a statement about the hierarchy. -/
def EvenMoves (N : OpenHier H A Ar ι St) : Prop :=
  ∀ i x, (N.base.model i).terminal x = false → ∃ D : ℝ,
    ∀ a ∈ (N.base.model i).robotMenu x, ∀ m ∈ ((N.base.model i).moveLawOf x a).support, m.1 = D

/-- If all moves of a law take the time `D`, the discount can be taken out of the mean.

* `α`: the places where a move can end (implicit)
* `μ`, `hμ`: the law of time and place; its chances add up to 1
* `D`, `hD`: the time that each move takes
* `ω`: the rate of the discount
* `u`: the count that holds during the move
* `w`: the count at the place where the move ends

The result is the equation. -/
theorem expect_sameTime {α : Type} {μ : Meas ℝ (ℝ × α)} (hμ : Meas.IsProb μ) {D : ℝ}
    (hD : ∀ m ∈ μ.support, m.1 = D) (ω u : ℝ) (w : α → ℝ) :
    (Meas.expect μ fun m => u * stayExp ω m.1 + expFactor ω m.1 * w m.2) =
      u * stayExp ω D + expFactor ω D * Meas.expect μ fun m => w m.2 := by
  have h1 : (Meas.expect μ fun m => u * stayExp ω m.1 + expFactor ω m.1 * w m.2) =
      Meas.expect μ fun m => u * stayExp ω D + expFactor ω D * w m.2 := by
    rw [expect_eq_sum μ _ subset_rfl, expect_eq_sum μ _ subset_rfl]
    exact sum_congr rfl fun m hm => by rw [hD m hm]
  have h2 : ∑ m ∈ μ.support, μ m = 1 := hμ.2
  rw [h1, expect_eq_sum μ _ subset_rfl, expect_eq_sum μ _ subset_rfl, mul_sum]
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, h2, one_mul]
  exact congrArg _ (sum_congr rfl fun m _ => by ring)

/-- **The long-term count before a move, if all moves take the time `D`**: the count of the present
power for this time, plus the discounted mean of the counts after the actions, with weights in
proportion to their power `−β/η`.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`: there are finitely many humans
* `N`, `hN`: a hierarchy that ends
* `p`, `hc`: the behaviour of the robot; it follows the soft rule
* `ix`, `up`, `hM`: a situation in which the robot moves: the present model with its state, and the
  situations above it
* `D`: the time that each move takes (implicit)
* `r`, `hr`: the mean count after each action; positive
* `h1`: for each action the discount can be taken out of the mean
* `h2`: `r` is the mean of the long-term counts after the move

The result is the equation. -/
theorem VL_even [Fintype H] (hN : N.Ok) {p : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    {ix : Σ i, St i} {up : Sit ι St} (hM : N.Moves (ix :: up)) {D : ℝ} {r : Ar → ℝ}
    (hr : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < r a)
    (h1 : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) =
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr D +
          expFactor N.par.ωr D * r a)
    (h2 : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) = r a) :
    N.VL p (ix :: up) = (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr D +
      expFactor N.par.ωr D *
        tiltedMean ((N.base.model ix.1).robotMenu ix.2) (N.par.β / N.par.η) r := by
  have ht : (N.base.model ix.1).terminal ix.2 = false := hM.2
  rw [OpenHier.VL_move hN p hM.1 ht, ← sum_softRule (t := (N.base.model ix.1).robotMenu ix.2)
    (hN.menu _ hM.1 hM.2) hr]
  refine sum_congr rfl fun a ha => ?_
  rw [h1 a ha, consistent_soft hc hM]
  refine congrArg (· * _) ?_
  have h3 : ∀ b ∈ (N.base.model ix.1).robotMenu ix.2, N.Q p (ix :: up) b = levelL N.par.η (r b) :=
    fun b hb => by rw [OpenHier.Q_eq hN, h2 b hb]
  show softRule ((N.base.model ix.1).robotMenu ix.2) N.par.β _ a = _
  simp only [softRule, ha, ite_true]
  rw [h3 a ha, sum_congr rfl fun b hb => by rw [h3 b hb]]

/-- **The factor by which errors can grow per move if all moves of a situation take equally long**:
the larger one of `1 + 2β` and `2β/η − 1`.

* `m`: the numbers of the metric

The result is a number. -/
noncomputable def evenPace (m : MetricPar) : ℝ := max (1 + 2 * m.β) (2 * m.β / m.η - 1)

/-- The factor is at least 1.

* `m`: the numbers of the metric (implicit)
* `hβ`: the softness is not negative

The result is the inequality. -/
theorem one_le_evenPace {m : MetricPar} (hβ : 0 ≤ m.β) : 1 ≤ evenPace m :=
  (by linarith : 1 ≤ 1 + 2 * m.β).trans (le_max_left _ _)

/-- The factor is at least as large as the one of the mean, `|1 − t| + t` with `t = β/η`.

* `m`: the numbers of the metric (implicit)
* `hβ`: the softness is not negative

The result is the inequality. -/
theorem abs_add_le_evenPace {m : MetricPar} (hβ : 0 ≤ m.β) :
    |1 - m.β / m.η| + m.β / m.η ≤ evenPace m := by
  rcases le_total (m.β / m.η) 1 with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), sub_add_cancel]
    exact one_le_evenPace hβ
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    ring

/-- **The bound for the error of the power, in bits**: `(1 + 2β/(g − 1) (g^n − 1)) ε₀` with `g =
evenPace m`. It is `ε₀` at the edge, and each move adds `2β` times the bound `g^n ε₀` for the
long-term level after the move.

* `m`: the numbers of the metric
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left

The result is a number of bits. -/
noncomputable def evenPower (m : MetricPar) (ε₀ : ℝ) (n : ℕ) : ℝ :=
  (1 + 2 * m.β / (evenPace m - 1) * (evenPace m ^ n - 1)) * ε₀

/-- At the edge the bound is `ε₀`.

* `m`: the numbers of the metric
* `ε₀`: how much the values at the edge differ, in bits

The result is the equation. -/
theorem evenPower_zero (m : MetricPar) (ε₀ : ℝ) : evenPower m ε₀ 0 = ε₀ := by
  simp [evenPower]

/-- What one more move adds to the bound for the power.

* `m`: the numbers of the metric (implicit)
* `hβ`: the softness is not negative
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left after the move

The result is the equation. -/
theorem evenPower_succ {m : MetricPar} (hβ : 0 ≤ m.β) (ε₀ : ℝ) (n : ℕ) :
    evenPower m ε₀ (n + 1) = evenPower m ε₀ n + 2 * (m.β * (evenPace m ^ n * ε₀)) := by
  have h1 : 2 * m.β / (evenPace m - 1) * (evenPace m - 1) = 2 * m.β := by
    refine div_mul_cancel_of_imp fun h => ?_
    have h2 := le_max_left (1 + 2 * m.β) (2 * m.β / m.η - 1)
    rw [evenPace] at h
    linarith
  rw [evenPower, evenPower, pow_succ]
  linear_combination evenPace m ^ n * ε₀ * h1

/-- The bound for the power grows with the number of moves.

* `m`: the numbers of the metric (implicit)
* `hβ`: the softness is not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative

The result is `Monotone`. -/
theorem evenPower_mono {m : MetricPar} (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀) : Monotone (evenPower m ε₀) :=
  monotone_nat_of_le_succ fun n => by
    rw [evenPower_succ hβ]
    exact le_add_of_nonneg_right (mul_nonneg two_pos.le (mul_nonneg hβ
      (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_evenPace hβ)) n) h0)))

/-- The bound for the power is at most the bound for the long-term level.

* `m`: the numbers of the metric (implicit)
* `hβ`: the softness is not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `n`: the number of moves left

The result is the inequality. -/
theorem evenPower_le {m : MetricPar} (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀) (n : ℕ) :
    evenPower m ε₀ n ≤ evenPace m ^ n * ε₀ := by
  have h1 := one_le_evenPace (m := m) hβ
  have h2 : 2 * m.β / (evenPace m - 1) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (sub_nonneg.2 h1)
    have := le_max_left (1 + 2 * m.β) (2 * m.β / m.η - 1)
    rw [evenPace]
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (one_le_pow₀ (n := n) h1))
  exact mul_le_mul_of_nonneg_right (by linarith) h0

/-- Two numbers that differ by at most 0 bits are equal.

* `x`, `y`, `h`: the two numbers

The result is the equation. -/
theorem upto_zero {x y : ℝ} (h : Upto 0 x y) : x = y := by
  obtain ⟨h1, h2⟩ := h
  rw [Real.rpow_zero, one_mul] at h1 h2
  exact le_antisymm h1 h2

/-- The bounds in terms of counts: the counts of what a person can reach differ by at most `ζ` times
the bound for the power, the long-term counts by at most `η` times the bound for the long-term
level, in bits. The proof goes by induction over the rank: `V_step` and `soft_shift` for a person,
`VL_even` and `tiltedMean_upto` for the long-term count.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`, `[Nonempty H]`: there are finitely many humans and at least one
* `N`, `N'`, `h`, `hE`: two hierarchies that are close to each other, with the same chances and
  times; in the first one all moves of a situation take equally long
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `hL`: the long-term counts at the edge differ by at most `η ε₀` bits
* `hN`, `hN'`, `hS`, `hS'`: both hierarchies end, and their numbers make sense
* `hξ`, `hη`, `hβ`: the numbers `ξ` and `η` of the metric are positive, the softness is not negative
* `p`, `p'`, `hc`, `hc'`: the behaviours of the robot in the two hierarchies; they follow the soft
  rule
* `s`: a situation

The result is the pair of both statements, the first one for each person. -/
theorem even_core [Fintype H] [Nonempty H] (h : Near N N' 0 ε₀) (hE : EvenMoves N)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, Upto (N.par.ζ * evenPower N.par ε₀ (N.base.rank s)) (N.V p j s) (N'.V p' j s)) ∧
      Upto (N.par.η * (evenPace N.par ^ N.base.rank s * ε₀)) (N.VL p s) (N'.VL p' s) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hζ := hS.zeta
  have c1 := one_le_evenPace (m := N.par) hβ
  have hm : Monotone fun n : ℕ => evenPace N.par ^ n * ε₀ := fun a b hab =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 hab) h0
  have hf := evenPower_mono (m := N.par) hβ h0
  have F0 : ∀ n : ℕ, 0 ≤ evenPower N.par ε₀ n := fun n =>
    h0.trans ((evenPower_zero N.par ε₀).ge.trans (hf (Nat.zero_le n)))
  have E0 : ∀ n : ℕ, 0 ≤ evenPace N.par ^ n * ε₀ := fun n =>
    mul_nonneg (pow_nonneg (zero_le_one.trans c1) n) h0
  have v1 : ∀ j s, 0 < N.V p j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s)
  have v1' : ∀ j s, 0 < N'.V p' j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s)
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p' s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp') s
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hμ0 : N'.base.hand s ≠ none := fun e => by
        rw [(h.hand_none s).2 e] at hμ
        cases hμ
      obtain ⟨μ', hμ'⟩ := Option.ne_none_iff_exists'.1 hμ0
      have hl : ∀ s' ∈ μ.support, N.base.rank s' < k := fun s' hs' =>
        hk ▸ hN.hand s μ hμ s' hs'
      refine ⟨fun j => ?_, ?_⟩
      · rw [OpenHier.V_hand hN p j hμ, OpenHier.V_hand hN' p' j hμ']
        have a1 : Upto (N.par.ζ * evenPower N.par ε₀ k) (Meas.expect μ (N.V p j))
            (Meas.expect μ (N'.V p' j)) :=
          expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
            ((ih _ (hl s' hs') s' rfl).1 j).mono (v1 _ _).le (v1' _ _).le
              (mul_le_mul_of_nonneg_left (hf (hl s' hs').le) hζ.le)
        have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (v1' j s).le
        rw [mul_zero] at a2
        have a3 := a1.trans a2
        rwa [add_zero] at a3
      · rw [OpenHier.VL_hand hN p hμ, OpenHier.VL_hand hN' p' hμ']
        have a1 : Upto (N.par.η * (evenPace N.par ^ k * ε₀)) (Meas.expect μ (N.VL p))
            (Meas.expect μ (N'.VL p')) :=
          expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
            ((ih _ (hl s' hs') s' rfl).2).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hm (hl s' hs').le) hη.le)
        have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (l1' s).le
        rw [mul_zero] at a2
        have a3 := a1.trans a2
        rwa [add_zero] at a3
    | none =>
      have hμ' := (h.hand_none s).1 hμ
      cases he : N.base.atEdge s with
      | true =>
        have hb : ε₀ ≤ evenPace N.par ^ k * ε₀ := le_mul_of_one_le_left h0 (one_le_pow₀ c1)
        have hb' : ε₀ ≤ evenPower N.par ε₀ k :=
          (evenPower_zero N.par ε₀).ge.trans (hf (Nat.zero_le k))
        refine ⟨fun j => ?_, ?_⟩
        · rw [OpenHier.V_edge p j hμ he, OpenHier.V_edge p' j hμ' ((h.atEdge s).trans he)]
          exact (h.edgeV j s).mono (zero_le_one.trans (hS.one_le_edge j s))
            (zero_le_one.trans (hS'.one_le_edge j s)) (mul_le_mul_of_nonneg_left hb' hζ.le)
        · rw [OpenHier.VL_edge p hμ he, OpenHier.VL_edge p' hμ' ((h.atEdge s).trans he)]
          exact (hL s).mono (hS.edge_pos s).le (hS'.edge_pos s).le
            (mul_le_mul_of_nonneg_left hb hη.le)
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          have hM' := (h.moves _).2 hM
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN hS hM)).symm⟩
          have hl : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
              ∀ x ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
                Upto (N.par.η * (evenPace N.par ^ m * ε₀))
                  (N.VL p ((⟨ix.1, x.2⟩ : Σ i, St i) :: up))
                  (N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)) := fun a ha x hx => by
            have hl : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.act ix.1 ix.2 up hμ ht a ha x hx
            exact ((ih _ hl _ rfl).2).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) hη.le)
          have way : ∀ j, ∀ y ∈ (N.base.model ix.1).ways j ix.2,
              Upto (N.par.ζ * evenPower N.par ε₀ m)
                (N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
                (N'.V p' j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) := fun j y hy => by
            have hl : N.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.way ix.1 ix.2 up hμ ht j y hy
            exact ((ih _ hl _ rfl).1 j).mono (v1 _ _).le (v1' _ _).le
              (mul_le_mul_of_nonneg_left (hf (Nat.lt_succ_iff.1 hl)) hζ.le)
          set q : Ar → ℝ := fun a => Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun x =>
            N.VL p ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) with eq
          set q' : Ar → ℝ := fun a => Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun x =>
            N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) with eq'
          have q0 : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < q a := fun a ha =>
            expect_pos (hS.move _ _ ht a ha) fun _ => l1 _
          have q0' : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < q' a := fun a ha =>
            expect_pos (hS.move _ _ ht a ha) fun _ => l1' _
          have qq : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
              Upto (N.par.η * (evenPace N.par ^ m * ε₀)) (q a) (q' a) := fun a ha =>
            expect_upto (hS.move _ _ ht a ha).1 fun x hx => hl a ha x hx
          have land : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
              (Meas.expect ((N'.base.model ix.1).moveLawOf ix.2 a) fun x =>
                N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)) = q' a := fun a ha =>
            (upto_zero (h.land ix.1 ix.2 ht a ha
              (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) fun x' => (l1' _).le)).symm
          have hQ : ∀ a ∈ N.base.menuAt (ix :: up), |N.Q p (ix :: up) a - N'.Q p' (ix :: up) a| ≤
              evenPace N.par ^ m * ε₀ := fun a ha => by
            rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.par, land a ha]
            exact (levelL_upto hη (q0 a ha) (q0' a ha)).2 (qq a ha)
          obtain ⟨τ, hτ, hr⟩ := soft_shift (hN.menu _ hμ he) hβ hQ
          have hr' : ∀ a ∈ N.base.menuAt (ix :: up),
              Upto (N.par.β * (evenPace N.par ^ m * ε₀)) (p' (ix :: up) a)
                ((2 : ℝ) ^ τ * p (ix :: up) a) := fun a ha => by
            rw [consistent_soft hc hM, consistent_soft hc' hM', h.menuAt, h.par]
            exact hr a ha
          have hV := fun j => V_step h hN hN' hS hS' hp hp' hM hτ (F0 m) le_rfl hr' j (way j)
          have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
          have hV' : ∀ j, Upto (N.par.ζ * evenPower N.par ε₀ (m + 1)) (N.V p j (ix :: up))
              (N'.V p' j (ix :: up)) := fun j => by
            have one : Upto (N.par.ζ * (N.par.β * (evenPace N.par ^ m * ε₀)))
                ((2 : ℝ) ^ (N.par.ζ * τ) * N.V p j (ix :: up)) (N.V p j (ix :: up)) := by
              have q := (upto_two_rpow (a := N.par.ζ * τ) (b := 0)
                (e := N.par.ζ * (N.par.β * (evenPace N.par ^ m * ε₀))) (by
                  rw [sub_zero, abs_mul, abs_of_nonneg hζ.le]
                  exact mul_le_mul_of_nonneg_left hτ hζ.le)).mul
                    (upto_self le_rfl (v1 j (ix :: up)).le) (u0 _).le (u0 _).le
                      (v1 _ _).le (v1 _ _).le
              rwa [Real.rpow_zero, one_mul, add_zero] at q
            refine ((hV j).trans one).symm.mono (v1 _ _).le (v1' _ _).le (le_of_eq ?_)
            rw [evenPower_succ hβ]
            ring
          refine ⟨hV', ?_⟩
          obtain ⟨D, hD⟩ := hE ix.1 ix.2 ht
          have hω : 0 < N.par.ωr := hS.rate
          have D0 : 0 ≤ D := by
            obtain ⟨a, ha⟩ : ((N.base.model ix.1).robotMenu ix.2).Nonempty := hN.menu _ hμ he
            have h1 := (hS.move _ _ ht a ha).2
            obtain ⟨x, hx⟩ : ((N.base.model ix.1).moveLawOf ix.2 a).support.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro h2
              rw [Finsupp.support_eq_empty.1 h2] at h1
              exact zero_ne_one h1
            exact hD a ha x hx ▸ hS.dur _ _ ht a ha x hx
          have e1 := VL_even hN hc hM (D := D) (r := q) q0 (fun a ha =>
            expect_sameTime (hS.move _ _ ht a ha) (hD a ha) _ _ fun x' =>
              N.VL p ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) fun a _ => rfl
          have e2 := VL_even hN' hc' hM' (D := D) (r := q')
            (fun a ha => q0' a (h.menu ix.1 ix.2 ▸ ha)) (fun a ha => by
              have ha' := h.menu ix.1 ix.2 ▸ ha
              have h1 := upto_zero (h.move ix.1 ix.2 ht a ha'
                ((2 : ℝ) ^ (-(N.par.η * N'.P p' (ix :: up))))
                (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) (u0 _).le
                  fun x' => (l1' _).le)
              rw [h.par, ← h1]
              exact expect_sameTime (hS.move _ _ ht a ha') (hD a ha') _ _ fun x' =>
                N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up))
            fun a ha => land a (h.menu ix.1 ix.2 ▸ ha)
          rw [h.par, h.menu] at e2
          rw [e1, e2]
          have hP : |N.P p (ix :: up) - N'.P p' (ix :: up)| ≤ evenPace N.par ^ (m + 1) * ε₀ := by
            rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans]
            refine le_trans ?_ (evenPower_le hβ h0 (m + 1))
            exact (levelP_upto hξ hS.humans hS.humans (d := 0)
              (fun j => (levelI_upto hζ (v1 _ _) (v1' _ _)).2 (hV' j)) fun j =>
                upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
          refine Upto.add ?_ ?_
          · rw [mul_comm _ (stayExp _ _), mul_comm _ (stayExp _ _)]
            refine Upto.const_mul (upto_two_rpow ?_) (OpenHier.stayExp_nonneg hω D0)
            rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_pos hη, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left hP hη.le
          · refine Upto.const_mul ?_ (Real.exp_pos _).le
            have pos : ∀ r : Ar → ℝ, (∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < r a) →
                0 ≤ tiltedMean ((N.base.model ix.1).robotMenu ix.2) (N.par.β / N.par.η) r :=
              fun r hr => div_nonneg (sum_nonneg fun a ha => (Real.rpow_pos_of_pos (hr a ha) _).le)
                (sum_nonneg fun a ha => (Real.rpow_pos_of_pos (hr a ha) _).le)
            refine (tiltedMean_upto (hN.menu _ hμ he) (div_nonneg hβ hη.le) q0 q0' qq).mono
              (pos _ q0) (pos _ q0') ?_
            have h1 := mul_le_mul_of_nonneg_right (abs_add_le_evenPace (m := N.par) hβ)
              (mul_nonneg hη.le (E0 m))
            refine h1.trans (le_of_eq ?_)
            rw [pow_succ']
            ring

/-- **If all moves of a situation take equally long, the powers differ by at most `evenPower` bits
and the long-term levels by at most `g^n ε₀` bits**, with `g = evenPace m` and `n` moves left.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`, `[Nonempty H]`: there are finitely many humans and at least one
* `N`, `N'`, `h`, `hE`: two hierarchies that are close to each other, with the same chances and
  times; in the first one all moves of a situation take equally long
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `hL`: the long-term counts at the edge differ by at most `η ε₀` bits
* `hN`, `hN'`, `hS`, `hS'`: both hierarchies end, and their numbers make sense
* `hξ`, `hη`, `hβ`: the numbers `ξ` and `η` of the metric are positive, the softness is not negative
* `p`, `p'`, `hc`, `hc'`: the behaviours of the robot in the two hierarchies; they follow the soft
  rule
* `s`: a situation

The result is the bound for each person, for the power and for the long-term level. -/
theorem near_even [Fintype H] [Nonempty H] (h : Near N N' 0 ε₀) (hE : EvenMoves N)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        evenPower N.par ε₀ (N.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ evenPower N.par ε₀ (N.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ evenPace N.par ^ N.base.rank s * ε₀ := by
  obtain ⟨h1, h2⟩ := even_core h hE hL hN hN' hS hS' hξ hη hβ h0 hc hc' s
  have hp := consistent_laws hN hc
  have hp' := consistent_laws hN' hc'
  have hI : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      evenPower N.par ε₀ (N.base.rank s) := fun j =>
    (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' hp' j s))).2 (h1 j)
  refine ⟨hI, ?_, ?_⟩
  · rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans]
    exact (levelP_upto hξ hS.humans hS.humans (d := 0) hI fun j =>
      upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
  · rw [L_eq, L_eq, h.par]
    exact (levelL_upto hη (OpenHier.VL_pos hN hS hp s) (OpenHier.VL_pos hN' hS' hp' s)).2 h2

/-- Two lists of numbers bound the errors of the long-term level and of the power, for robots with a
given set of actions and for each pair of hierarchies with one person and one model like this: all
moves of a situation take equally long, both have the same chances and times, their values at the
edge differ by at most `ε₀` bits, and in both the robot follows the soft rule.

* `Ar`: the actions of the robot
* `m`: the numbers of the metric
* `ε₀`: how much the values at the edge differ, in bits
* `E`: the bounds for the long-term level, for each number of moves left
* `F`: the bounds for the power, for each number of moves left

The result is a statement about the two lists. -/
def EvenBounds (Ar : Type) (m : MetricPar) (ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  ∀ N N' : OpenHier Unit Unit Ar Unit PlaceSt, N.par = m → EvenMoves N → Near N N' 0 ε₀ → N.Ok →
    N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
      ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
        |N.L p s - N'.L p' s| ≤ E (N.base.rank s) ∧ |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- The bounds of `near_even`, written with `EvenBounds`, for each set of actions.

* `m`: the numbers of the metric (implicit)
* `hξ`, `hη`, `hβ`: the numbers `ξ` and `η` of the metric are positive, the softness is not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `Ar`: the actions of the robot

The result is `EvenBounds`. -/
theorem evenBounds_of {m : MetricPar} (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) {ε₀ : ℝ}
    (h0 : 0 ≤ ε₀) (Ar : Type) : EvenBounds Ar m ε₀ (fun n => evenPace m ^ n * ε₀)
      (evenPower m ε₀) := by
  intro N N' h1 hN h2 h3 h4 h5 h6 h7 p p' h8 h9 s
  subst h1
  obtain ⟨-, h10, h11⟩ := near_even h2 hN h7 h3 h4 h5 h6 hξ hη hβ h0 h8 h9 s
  exact ⟨h11, h10⟩

/-- For `β ≤ η (1 + β)` the factor is `1 + 2β`.

* `m`: the numbers of the metric (implicit)
* `hη`: the exponent of the long-term level is positive
* `h`: the condition

The result is the equation. -/
theorem evenPace_eq {m : MetricPar} (hη : 0 < m.η) (h : m.β ≤ m.η * (1 + m.β)) :
    evenPace m = 1 + 2 * m.β := by
  refine max_eq_left ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hη]
  linarith

/-- For `β ≤ η (1 + β)` the bound for the power is `(1 + 2β)^n ε₀`, too.

* `m`: the numbers of the metric (implicit)
* `hη`, `hβ`: these numbers of the metric are positive
* `h`: the condition
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left

The result is the equation. -/
theorem evenPower_eq {m : MetricPar} (hη : 0 < m.η) (hβ : 0 < m.β) (h : m.β ≤ m.η * (1 + m.β))
    (ε₀ : ℝ) (n : ℕ) : evenPower m ε₀ n = (1 + 2 * m.β) ^ n * ε₀ := by
  rw [evenPower, evenPace_eq hη h, add_sub_cancel_left, div_self (by positivity), one_mul,
    add_sub_cancel]

/-- **For `β ≤ η (1 + β)` the least bounds are `(1 + 2β)^n ε₀` for both the long-term level and the
power**, already for robots with two actions: two lists of numbers bound the errors if and only if
they are nowhere below these numbers.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: these numbers of the metric are positive
* `h`: the condition; it holds for all `η ≥ 1` and for all `β ≤ η`
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `E`, `F`: the bounds for the long-term level and for the power

The result is the equivalence. -/
theorem evenBounds_two {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h : m.β ≤ m.η * (1 + m.β)) {ε₀ : ℝ}
    (h0 : 0 ≤ ε₀) {E F : ℕ → ℝ} : EvenBounds Bool m ε₀ E F ↔
      ∀ n, (1 + 2 * m.β) ^ n * ε₀ ≤ E n ∧ (1 + 2 * m.β) ^ n * ε₀ ≤ F n := by
  refine ⟨fun hE n => ?_, fun hE N N' h1 hN h2 h3 h4 h5 h6 h7 p p' h8 h9 s => ?_⟩
  · have key : ∀ B, B < (1 + 2 * m.β) ^ n * ε₀ → B < E n ∧ B < F n := fun B hB => by
      obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, k0, p, p', k8, k9, s, k10, k11, k12⟩ :=
        error_grows hζ hξ hη hβ hp₀ hω h0 n hB
      have h1 := hE N N' k1 (fun i x _ => ⟨1, fun a _ => k0 i x a⟩) k2 k3 k4 k5 k6 k7 p p' k8 k9 s
      rw [k10, abs_sub_comm, abs_sub_comm (N.P p s)] at h1
      exact ⟨(k12.trans_le (le_abs_self _)).trans_le h1.1,
        (k11.trans_le (le_abs_self _)).trans_le h1.2⟩
    exact ⟨le_of_forall_lt fun B hB => (key B hB).1, le_of_forall_lt fun B hB => (key B hB).2⟩
  · obtain ⟨h10, h11⟩ := evenBounds_of hξ hη hβ.le h0 Bool N N' h1 hN h2 h3 h4 h5 h6 h7 p p' h8 h9 s
    simp only [evenPace_eq hη h] at h10
    rw [evenPower_eq hη hβ h] at h11
    exact ⟨h10.trans (hE _).1, h11.trans (hE _).2⟩

end Rough
end SafeAgents
