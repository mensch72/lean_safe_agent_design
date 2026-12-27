import Trial.Rules.RoughTrees

/-!
# The least bounds if chances, times and end values are wrong

`near_both` in `RoughBoth.lean` compares two hierarchies whose chances and times differ by at most
`ε` bits and whose values at the end differ by at most `ε₀` bits. If the robot follows its soft rule
in both and `n` moves are left, the power differs by at most `ruleP m ε ε₀ n` bits and the long-term
level by at most `ruleL m ε ε₀ n` bits. This file shows that these are the least bounds, for all
positive numbers of the metric.

* `both_grow`: one pair of hierarchies comes as close to both bounds as one likes, for every number
  of moves.
* **`bothBounds_iff`: numbers `E n` and `F n` bound the errors of the long-term level and of the
  power in all such pairs of hierarchies if and only if `ruleL m ε ε₀ n ≤ E n` and `ruleP m ε ε₀ n ≤
  F n` for all `n`.** `BothBounds` looks only at pairs with one person and one model, in which the
  robot has two actions; by `near_both` the same bounds hold for all hierarchies.

If the robot behaves in the same way in both hierarchies, `fixedBounds_iff` in
`RoughFixedGrows.lean` has the least bounds.

## The proof

The pair is the one of `RoughTrees.lean`. Its situations are finite trees, so a situation with given
numbers can be built from its end.

* `LowApart` says that the long-term levels in the two hierarchies can be `e` bits apart, at
  long-term counts as small as one likes. `PowApart` says that the powers can be `f` bits apart, at
  every large count.
* `tilt`: if the long-term levels after the move can be almost `e₀` bits apart, there are four
  branches for which the chance of help differs by almost `shiftOf m ε e₀` bits. The robot may help
  as rarely as one likes.
* `pow_step`: the way of the person succeeds with a chance that differs by these bits and by `ε`
  bits more. If it leads to a tree with great power, the difference there is added.
* For the long-term level there are three constructions. In `low_step` the levels differ by the
  power now, and the chance of help differs as in `tilt`. In `low_late` they differ by the level of
  one branch, and all other branches come late. In `low_first`, for one move only, they differ by
  the power now and by the chance that the robot turns away.
* `apart` puts these steps together for all numbers of moves.
-/

namespace SafeAgents.Rough
open Hierarchy Constrained OpenHier Filter Topology

variable {m : MetricPar} {ε ε₀ : ℝ} {C W : Bool → Tree → ℝ} {n : ℕ}

/-- In the hierarchy with the sign of the tree the outcome `b = a` of an action `a` has the greater
chance.

* `s`: the sign of the tree
* `a`: the action

The result is the equation. -/
theorem turn_same (s a : Bool) : turn s s a = a := by cases s <;> cases a <;> rfl

/-- In the other hierarchy the other outcome has the greater chance.

* `s`: the sign of the tree
* `a`: the action

The result is the equation. -/
theorem turn_other (s a : Bool) : turn (!s) s a = !a := by cases s <;> cases a <;> rfl

/-- In the hierarchy with the sign of the end its values are not raised.

* `ε₀`: the error of the values at the end, in bits
* `s`: the sign of the end

The result is the equation. -/
theorem gap_same (ε₀ : ℝ) (s : Bool) : gap ε₀ s s = 0 := by simp [gap]

/-- In the other hierarchy the values of the end are raised by `ε₀` bits.

* `ε₀`: the error of the values at the end, in bits
* `s`: the sign of the end

The result is the equation. -/
theorem gap_other (ε₀ : ℝ) (s : Bool) : gap ε₀ (!s) s = ε₀ := by cases s <;> simp [gap]

/-- A power of 2 is positive.

* `x`: the exponent

The result is the inequality. -/
theorem two_pow_pos (x : ℝ) : (0 : ℝ) < 2 ^ x := Real.rpow_pos_of_pos two_pos x

/-- A greater exponent gives a greater power of 2.

* `x`, `y`, `h`: two exponents, the first one smaller

The result is the inequality. -/
theorem two_pow_lt {x y : ℝ} (h : x < y) : (2 : ℝ) ^ x < 2 ^ y :=
  Real.rpow_lt_rpow_of_exponent_lt one_lt_two h

/-- A mean of two long-term counts can differ by `ε` bits more than the counts themselves: the count
that matters has the smaller chance in one hierarchy and the greater one in the other, and the
second count is very small.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `hη`: the exponent of the long-term level is positive
* `A`, `hA`: the count that matters, in the first hierarchy
* `A'`: the same count in the second hierarchy (implicit)
* `e₁`, `h`: by how many bits the two levels differ
* `e`, `he`: a number below `e₁ + ε/η`

The result: a number `z` such that the levels of the means differ by `e` bits if the second count is
at most `z` in the first hierarchy. -/
theorem mixed_pair (hη : 0 < m.η) {A A' e₁ e : ℝ} (hA : 0 < A)
    (h : (2 : ℝ) ^ (m.η * e₁) * A ≤ A') (he : e < e₁ + ε / m.η) :
    ∃ z : ℝ, 0 < z ∧ ∀ D D', D ≤ z → 0 ≤ D' →
      (2 : ℝ) ^ (m.η * e) * (share ε true * A + share ε false * D) ≤
        share ε false * A' + share ε true * D' := by
  have hK : (2 : ℝ) ^ (m.η * e) < 2 ^ ε * 2 ^ (m.η * e₁) := by
    rw [← Real.rpow_add two_pos]
    refine two_pow_lt ?_
    have h1 := mul_lt_mul_of_pos_left he hη
    rwa [mul_add, mul_div_cancel₀ _ hη.ne', add_comm] at h1
  have a1 := two_pow_pos (m.η * e)
  have a2 := share_pos ε true
  have a3 := share_pos ε false
  have a4 := two_pow_pos ε
  obtain ⟨K₁, h1⟩ : ∃ K₁, K₁ = (2 : ℝ) ^ (m.η * e) := ⟨_, rfl⟩
  obtain ⟨E, h2⟩ : ∃ E, E = (2 : ℝ) ^ (m.η * e₁) := ⟨_, rfl⟩
  rw [← h1] at hK a1 ⊢
  rw [← h2] at hK h
  refine ⟨(2 ^ ε * E - K₁) * (share ε true * A) / (K₁ * share ε false),
    div_pos (mul_pos (sub_pos.2 hK) (mul_pos a2 hA)) (mul_pos a1 a3), fun D D' hD hD' => ?_⟩
  have h3 : K₁ * share ε false * D ≤ (2 ^ ε * E - K₁) * (share ε true * A) := by
    have := (le_div_iff₀ (mul_pos a1 a3)).1 hD
    linarith
  have h4 : share ε false * (E * A) ≤ share ε false * A' := mul_le_mul_of_nonneg_left h a3.le
  have h5 := mul_nonneg a2.le hD'
  have h6 : share ε false * (E * A) = 2 ^ ε * E * (share ε true * A) := by
    rw [share_false]
    ring
  calc K₁ * (share ε true * A + share ε false * D) =
        K₁ * (share ε true * A) + K₁ * share ε false * D := by ring
    _ ≤ K₁ * (share ε true * A) + (2 ^ ε * E - K₁) * (share ε true * A) := by linarith
    _ = share ε false * (E * A) := by rw [h6]; ring
    _ ≤ _ := by linarith

/-- If the long-term count after help is much greater than after turning away, the chance of help
differs by almost as many bits as the ratio of the counts.

* `x`, `y`, `h`: two numbers of bits, the first one smaller

The result: a number `R₀` such that the chances `1/(1 + R)` and `1/(1 + R')` differ by `x` bits if
the ratios `R ≥ R₀` and `R'` differ by `y` bits. -/
theorem odds_up {x y : ℝ} (h : x < y) : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R R', R₀ ≤ R → 0 ≤ R' →
    (2 : ℝ) ^ y * R' ≤ R → (2 : ℝ) ^ x * (1 / (1 + R)) ≤ 1 / (1 + R') := by
  have a1 := two_pow_pos x
  have a2 := two_pow_pos y
  have a3 := two_pow_lt h
  refine ⟨2 ^ x * 2 ^ y / (2 ^ y - 2 ^ x), div_pos (mul_pos a1 a2) (sub_pos.2 a3),
    fun R R' hR hR' hRR => ?_⟩
  have h1 := (div_le_iff₀ (sub_pos.2 a3)).1 hR
  have hR0 : 0 < R := (div_pos (mul_pos a1 a2) (sub_pos.2 a3)).trans_le hR
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith), one_mul]
  have h2 : (2 : ℝ) ^ y * (2 ^ x * (1 + R')) ≤ 2 ^ y * (1 + R) := by
    have h3 := mul_le_mul_of_nonneg_left hRR a1.le
    nlinarith
  exact le_of_mul_le_mul_left h2 a2

/-- If the long-term count after help is much smaller than after turning away, the chance of turning
away differs by almost as many bits as the ratio of the counts.

* `x`, `y`, `h`: two numbers of bits, the first one smaller

The result: a number `R₀` such that the chances of turning away differ by `x` bits if the ratios `R
≤ R₀` and `R'` differ by `y` bits. -/
theorem odds_down {x y : ℝ} (h : x < y) : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R R', R ≤ R₀ → 0 ≤ R → 0 ≤ R' →
    (2 : ℝ) ^ y * R' ≤ R → (2 : ℝ) ^ x * (1 - 1 / (1 + R')) ≤ 1 - 1 / (1 + R) := by
  have a1 := two_pow_pos x
  have a2 := two_pow_pos y
  have a3 := two_pow_lt h
  refine ⟨(2 ^ y - 2 ^ x) / 2 ^ x, div_pos (sub_pos.2 a3) a1, fun R R' hR hR0 hR' hRR => ?_⟩
  have h1 := (le_div_iff₀ a1).1 hR
  have e1 : 1 - 1 / (1 + R') = R' / (1 + R') := by
    have : 1 + R' ≠ 0 := by positivity
    field_simp
    ring
  have e2 : 1 - 1 / (1 + R) = R / (1 + R) := by
    have : 1 + R ≠ 0 := by positivity
    field_simp
    ring
  rw [e1, e2, mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
  have h4 : (2 : ℝ) ^ x * (1 + R) ≤ 2 ^ y := by linarith
  calc (2 : ℝ) ^ x * R' * (1 + R) = (2 ^ x * (1 + R)) * R' := by ring
    _ ≤ 2 ^ y * R' := mul_le_mul_of_nonneg_right h4 hR'
    _ ≤ R := hRR
    _ ≤ R * (1 + R') := le_mul_of_one_le_right hR0 (by linarith)

/-- If the long-term counts after the two actions differ by `e` bits of level each, in opposite
directions, the ratio in the soft rule differs by `2 β e` bits.

* `m`: the numbers of the metric (implicit)
* `hη`: the exponent of the long-term level is positive
* `hβ`: the strength of the reaction is not negative
* `X`, `Y`: the mean long-term counts after help and after turning away in the first hierarchy
* `X'`, `Y'`: the same in the second hierarchy
* `e`: the difference of the levels in bits (implicit)
* `hX'`, `hY`: these two counts are positive
* `h1`: after help the level is `e` bits lower in the first hierarchy
* `h2`: after turning away it is `e` bits lower in the second hierarchy

The result is the inequality. -/
theorem odds_pair (hη : 0 < m.η) (hβ : 0 ≤ m.β) {X X' Y Y' e : ℝ} (hX' : 0 < X') (hY : 0 < Y)
    (h1 : (2 : ℝ) ^ (m.η * e) * X' ≤ X) (h2 : (2 : ℝ) ^ (m.η * e) * Y ≤ Y') :
    (2 : ℝ) ^ (2 * (m.β * e)) * (X' / Y') ^ (m.β / m.η) ≤ (X / Y) ^ (m.β / m.η) := by
  have a1 := two_pow_pos (m.η * e)
  have hY' : 0 < Y' := (mul_pos a1 hY).trans_le h2
  have h3 : (2 : ℝ) ^ (2 * (m.η * e)) * (X' / Y') ≤ X / Y := by
    have e1 : (2 : ℝ) ^ (2 * (m.η * e)) = 2 ^ (m.η * e) * 2 ^ (m.η * e) := by
      rw [← Real.rpow_add two_pos]
      ring_nf
    rw [e1, mul_div_assoc', div_le_div_iff₀ hY' hY]
    calc 2 ^ (m.η * e) * 2 ^ (m.η * e) * X' * Y = (2 ^ (m.η * e) * X') * (2 ^ (m.η * e) * Y) := by
          ring
      _ ≤ X * Y' := mul_le_mul h1 h2 (mul_pos a1 hY).le ((mul_pos a1 hX').le.trans h1)
  have h4 := Real.rpow_le_rpow (mul_nonneg (two_pow_pos _).le (div_pos hX' hY').le) h3
    (div_nonneg hβ hη.le)
  rw [Real.mul_rpow (two_pow_pos _).le (div_pos hX' hY').le, ← Real.rpow_mul two_pos.le] at h4
  rwa [show 2 * (m.η * e) * (m.β / m.η) = 2 * (m.β * e) by field_simp] at h4

/-- **After `n` moves the long-term levels can be `e` bits apart**, in both directions and at
long-term counts as small as one likes.

* `m`: the numbers of the metric
* `W`: the long-term count of each tree in each hierarchy
* `n`: the number of moves left
* `e`: the difference of the levels in bits

The result: for each sign `s` and each `z > 0` there is a tree with `n` moves left whose long-term
count in the hierarchy `!s` is at most `z` and whose long-term level there is at least `e` bits
lower than in the hierarchy `s`. -/
def LowApart (m : MetricPar) (W : Bool → Tree → ℝ) (n : ℕ) (e : ℝ) : Prop :=
  ∀ (s : Bool) (z : ℝ), 0 < z → ∃ t : Tree, t.depth = n ∧ W (!s) t ≤ z ∧
    (2 : ℝ) ^ (m.η * e) * W s t ≤ W (!s) t

/-- **After `n` moves the powers can be `f` bits apart**, in both directions and at every large
count.

* `m`: the numbers of the metric
* `C`: the count of the person at each tree in each hierarchy
* `n`: the number of moves left
* `f`: the difference of the powers in bits

The result: for each sign `s` there is a number `M₀` such that for each `M ≥ M₀` there is a tree
with `n` moves left whose count in the hierarchy `s` is `M` and whose power in the hierarchy `!s` is
at least `f` bits higher. -/
def PowApart (m : MetricPar) (C : Bool → Tree → ℝ) (n : ℕ) (f : ℝ) : Prop :=
  ∀ s : Bool, ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∃ t : Tree, t.depth = n ∧ C s t = M ∧
    (2 : ℝ) ^ (m.ζ * f) * M ≤ C (!s) t

/-- The tree of `LowApart` can be chosen with small long-term counts in both hierarchies.

* `m`: the numbers of the metric (implicit)
* `W`: the long-term count of each tree in each hierarchy (implicit)
* `n`: the number of moves left (implicit)
* `e`, `h`: a difference of the levels that can occur after `n` moves
* `s`: the hierarchy with the higher level
* `z`, `hz`: a positive bound for the counts

The result is such a tree. -/
theorem LowApart.small {e : ℝ} (h : LowApart m W n e) (s : Bool) {z : ℝ} (hz : 0 < z) :
    ∃ t : Tree, t.depth = n ∧ (∀ r, W r t ≤ z) ∧ (2 : ℝ) ^ (m.η * e) * W s t ≤ W (!s) t := by
  have a1 := two_pow_pos (m.η * e)
  obtain ⟨t, h1, h2, h3⟩ := h s (min z (2 ^ (m.η * e) * z)) (lt_min hz (mul_pos a1 hz))
  have h4 : W s t ≤ z := le_of_mul_le_mul_left ((h3.trans h2).trans (min_le_right _ _)) a1
  refine ⟨t, h1, fun r => ?_, h3⟩
  have h5 : W (!s) t ≤ z := h2.trans (min_le_left _ _)
  cases r <;> cases s <;> assumption

/-- The chance of help is positive and at most 1.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome

The result: both inequalities. -/
theorem help_mem (H : Reads m ε ε₀ C W) (r s : Bool) (k : Bool → Bool → Tree) :
    0 < help m ε W r s k ∧ help m ε W r s k ≤ 1 := by
  have h1 : 0 < avg ε (turn r s true) fun b => W r (k true b) := avg_pos _ fun b => H.pos _ _
  have h2 : 0 < avg ε (turn r s false) fun b => W r (k false b) := avg_pos _ fun b => H.pos _ _
  have h3 := Real.rpow_pos_of_pos (div_pos h1 h2) (m.β / m.η)
  unfold help odds
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- **The chance of help differs by almost `shiftOf m ε e₀` bits** if the four branches are chosen
well: after help the levels differ in one direction, after turning away in the other one, and each
difference is raised by the chances of the outcomes.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `n`: the number of moves left (implicit)
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `e₀`, `hL`: below `e₀` bits the long-term levels can be apart after `n` moves
* `e`, `he`: a number below `e₀`
* `x`, `hx`: a number below `shiftOf m ε e₀`
* `s`: the sign of the tree
* `z`, `hz`: a positive bound for the long-term counts of the branches
* `δ`, `hδ`: a positive bound for the chance of help in the hierarchy `s`

The result: four branches with `n` moves left and small counts; in the hierarchy `s` the robot helps
with a chance of at most `δ`, in the other one with a chance that is at least `x` bits higher; and
the level of the branch `k true false` is at least `e` bits higher in the hierarchy `s`. -/
theorem tilt (H : Reads m ε ε₀ C W) (hη : 0 < m.η) (hβ : 0 < m.β) {e₀ : ℝ}
    (hL : ∀ e < e₀, LowApart m W n e) {e x : ℝ} (he : e < e₀) (hx : x < shiftOf m ε e₀) (s : Bool)
    {z δ : ℝ} (hz : 0 < z) (hδ : 0 < δ) : ∃ k : Bool → Bool → Tree,
      (∀ a b, (k a b).depth = n) ∧ (∀ r a b, W r (k a b) ≤ z) ∧ help m ε W s s k ≤ δ ∧
        (2 : ℝ) ^ x * help m ε W s s k ≤ help m ε W (!s) s k ∧
          (2 : ℝ) ^ (m.η * e) * W s (k true false) ≤ W (!s) (k true false) := by
  have hx' : x / (2 * m.β) < e₀ + ε / m.η := by
    rw [div_lt_iff₀ (by linarith)]
    unfold shiftOf at hx
    linarith
  obtain ⟨d, hd⟩ : ∃ d, d = e₀ + ε / m.η - x / (2 * m.β) := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  have k1 : e₀ - d / 3 < e₀ := by linarith
  have k2 : e₀ + ε / m.η - 2 * d / 3 < e₀ - d / 3 + ε / m.η := by linarith
  have k3 : x < 2 * (m.β * (e₀ + ε / m.η - 2 * d / 3)) := by
    have : x / (2 * m.β) < e₀ + ε / m.η - 2 * d / 3 := by linarith
    rw [div_lt_iff₀ (by linarith)] at this
    linarith
  obtain ⟨t₁, a1, a2, a3⟩ := (hL _ k1).small (!s) hz
  rw [Bool.not_not] at a3
  obtain ⟨z₂, b0, b1⟩ := mixed_pair hη (H.pos (!s) t₁) a3 k2
  obtain ⟨t₂, c1, c2, c3⟩ := (hL _ he).small s (lt_min hz b0)
  have hX' := b1 (W (!s) t₂) (W s t₂) ((c2 _).trans (min_le_right _ _)) (H.pos _ _).le
  obtain ⟨X, hX⟩ : ∃ X, X = share ε false * W s t₁ + share ε true * W s t₂ := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ add_pos (mul_pos (share_pos _ _) (H.pos _ _))
    (mul_pos (share_pos _ _) (H.pos _ _))
  obtain ⟨R₀, d0, d1⟩ := odds_up k3
  have hρ : 0 < m.β / m.η := div_pos hβ hη
  obtain ⟨B, hB⟩ : ∃ B, B = max R₀ (1 / δ) := ⟨_, rfl⟩
  have B0 : 0 < B := hB ▸ d0.trans_le (le_max_left _ _)
  have B1 := Real.rpow_pos_of_pos B0 (1 / (m.β / m.η))
  have z0 : 0 < min z (X / B ^ (1 / (m.β / m.η))) := lt_min hz (div_pos X0 B1)
  obtain ⟨t₃, f1, f2, f3⟩ := (hL _ k1).small s z0
  obtain ⟨z₄, g0, g1⟩ := mixed_pair hη (H.pos s t₃) f3 k2
  obtain ⟨t₄, i1, i2, i3⟩ := (hL _ k1).small s (lt_min z0 g0)
  have hY' := g1 (W s t₄) (W (!s) t₄) ((i2 _).trans (min_le_right _ _)) (H.pos _ _).le
  refine ⟨fun a b => bif a then (bif b then t₁ else t₂) else (bif b then t₃ else t₄), ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> assumption
  · intro r a b
    cases a <;> cases b
    · exact (i2 r).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (f2 r).trans (min_le_left _ _)
    · exact (c2 r).trans (min_le_left _ _)
    · exact a2 r
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = share ε true * W s t₃ + share ε false * W s t₄ := ⟨_, rfl⟩
    have Y0 : 0 < Y := hY ▸ add_pos (mul_pos (share_pos _ _) (H.pos _ _))
      (mul_pos (share_pos _ _) (H.pos _ _))
    have Y1 : Y ≤ X / B ^ (1 / (m.β / m.η)) := by
      refine le_trans ?_ (min_le_right z _)
      have : Y = avg ε false fun b => W s (bif b then t₃ else t₄) := hY
      rw [this]
      refine avg_le _ fun b => ?_
      cases b
      · exact (i2 s).trans (min_le_left _ _)
      · exact f2 s
    have R1 : B ≤ (X / Y) ^ (m.β / m.η) := by
      have h1 : B ^ (1 / (m.β / m.η)) ≤ X / Y := by
        rw [le_div_iff₀ Y0]
        have := (le_div_iff₀ B1).1 Y1
        linarith
      have h2 := Real.rpow_le_rpow B1.le h1 hρ.le
      rwa [← Real.rpow_mul B0.le, one_div_mul_cancel hρ.ne', Real.rpow_one] at h2
    have e1 : help m ε W s s (fun a b => bif a then (bif b then t₁ else t₂) else
        (bif b then t₃ else t₄)) = 1 / (1 + (X / Y) ^ (m.β / m.η)) := by
      rw [help, turn_same, turn_same, hX, hY]
      rfl
    obtain ⟨X', eX⟩ : ∃ X', X' = share ε true * W (!s) t₁ + share ε false * W (!s) t₂ := ⟨_, rfl⟩
    obtain ⟨Y', eY⟩ : ∃ Y', Y' = share ε false * W (!s) t₃ + share ε true * W (!s) t₄ := ⟨_, rfl⟩
    have X0' : 0 < X' := eX ▸ add_pos (mul_pos (share_pos _ _) (H.pos _ _))
      (mul_pos (share_pos _ _) (H.pos _ _))
    have Y0' : 0 < Y' := eY ▸ add_pos (mul_pos (share_pos _ _) (H.pos _ _))
      (mul_pos (share_pos _ _) (H.pos _ _))
    have e2 : help m ε W (!s) s (fun a b => bif a then (bif b then t₁ else t₂) else
        (bif b then t₃ else t₄)) = 1 / (1 + (X' / Y') ^ (m.β / m.η)) := by
      rw [help, turn_other, turn_other, eX, eY]
      rfl
    rw [← hX, ← eX] at hX'
    rw [← hY, ← eY] at hY'
    have h5 := odds_pair hη hβ.le X0' Y0 hX' hY'
    rw [e1, e2]
    refine ⟨?_, d1 _ _ ((le_max_left _ _).trans (hB ▸ R1))
      (Real.rpow_nonneg (div_pos X0' Y0').le _) h5, c3⟩
    have h6 : 1 / δ ≤ (X / Y) ^ (m.β / m.η) := (le_max_right R₀ _).trans (hB ▸ R1)
    rw [div_le_iff₀ (by positivity)]
    have h7 := (div_le_iff₀ hδ).1 h6
    linarith

/-- A sign differs from its opposite.

* `s`: the sign

The result is the equation. -/
theorem xor_other (s : Bool) : xor (!s) s = true := by cases s <;> rfl

/-- **The step for the power, for given branches**: if the chance of help differs by `x` bits, the
powers can differ by almost `f₁ + ε + x` bits.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `n`: the number of moves left (implicit)
* `hζ`: the exponent for sure chances is positive
* `hp₀`: the volume with which the metric compares is positive
* `f₁`, `hP`: a difference of the powers that can occur after `n` moves
* `x`: the difference of the chances of help in bits (implicit)
* `f`, `hf`: a number below `f₁ + ε + x`
* `s`: the sign of the tree

The result: a number `M₀` with the following property. For each `M ≥ M₀` and all branches and times,
if the chance of help is at least `x` bits higher in the hierarchy `!s`, there is a tree `w` for the
way such that the count in the hierarchy `s` is `M` and the power in the hierarchy `!s` is at least
`f` bits higher. -/
theorem raise (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) {f₁ x f : ℝ}
    (hP : PowApart m C n f₁) (hf : f < f₁ + ε + x) (s : Bool) : ∃ M₀ : ℝ, ∀ M, M₀ ≤ M →
      ∀ (k : Bool → Bool → Tree) (T : Bool → Bool → ℝ),
        (2 : ℝ) ^ x * help m ε W s s k ≤ help m ε W (!s) s k →
          ∃ w : Tree, w.depth = n ∧ C s (.node s w k T) = M ∧
            (2 : ℝ) ^ (m.ζ * f) * M ≤ C (!s) (.node s w k T) := by
  obtain ⟨M₁, hM₁⟩ := hP s
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = (1 / m.p₀) ^ (1 - m.ζ) := ⟨_, rfl⟩
  have hκ : 0 < κ := eκ ▸ Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _
  obtain ⟨K, eK⟩ : ∃ K, K = (2 : ℝ) ^ (m.ζ * (f₁ + ε + x)) := ⟨_, rfl⟩
  have hK : (2 : ℝ) ^ (m.ζ * f) < K := eK ▸ two_pow_lt (mul_lt_mul_of_pos_left hf hζ)
  refine ⟨max (1 + κ * max M₁ 1) (K / (K - 2 ^ (m.ζ * f))), fun M hM k T hh => ?_⟩
  obtain ⟨h0, h1⟩ := help_mem H s s k
  have y0 := share_pos ε true
  obtain ⟨h, eh⟩ : ∃ h, h = help m ε W s s k := ⟨_, rfl⟩
  rw [← eh] at h0 h1 hh
  have hy : 0 < h * share ε true := mul_pos h0 y0
  have q0 : 0 < (h * share ε true) ^ m.ζ := Real.rpow_pos_of_pos hy _
  have q1 : (h * share ε true) ^ m.ζ ≤ 1 :=
    Real.rpow_le_one hy.le ((mul_le_of_le_one_left y0.le h1).trans (share_le _ _)) hζ.le
  have hM2 : κ * max M₁ 1 ≤ M - 1 := by
    have := (le_max_left _ _).trans hM
    linarith
  have hw : M₁ ≤ (M - 1) / (κ * (h * share ε true) ^ m.ζ) := by
    have m0 : 0 < max M₁ 1 := zero_lt_one.trans_le (le_max_right _ _)
    rw [le_div_iff₀ (mul_pos hκ q0)]
    calc M₁ * (κ * (h * share ε true) ^ m.ζ) ≤ max M₁ 1 * (κ * (h * share ε true) ^ m.ζ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hκ q0).le
      _ ≤ max M₁ 1 * (κ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q1 hκ.le) m0.le
      _ ≤ M - 1 := by linarith
  obtain ⟨w, w1, w2, w3⟩ := hM₁ _ hw
  have eM : κ * (h * share ε true) ^ m.ζ * ((M - 1) / (κ * (h * share ε true) ^ m.ζ)) = M - 1 :=
    mul_div_cancel₀ _ (mul_pos hκ q0).ne'
  refine ⟨w, w1, ?_, ?_⟩
  · rw [H.nodeC, Bool.xor_self, ← eκ, ← eh, w2, Bool.not_false, eM]
    ring
  · rw [H.nodeC, xor_other, ← eκ, Bool.not_true]
    obtain ⟨V, hV⟩ : ∃ V, V = (M - 1) / (κ * (h * share ε true) ^ m.ζ) := ⟨_, rfl⟩
    rw [← hV] at w3 eM
    have p1 := two_pow_pos (m.ζ * f₁)
    have p2 := two_pow_pos (m.ζ * (ε + x))
    have h6 : (2 : ℝ) ^ (m.ζ * (ε + x)) * (h * share ε true) ^ m.ζ ≤
        (help m ε W (!s) s k * share ε false) ^ m.ζ := by
      have h7 : (2 : ℝ) ^ (ε + x) * (h * share ε true) ≤ help m ε W (!s) s k * share ε false := by
        rw [share_false, Real.rpow_add two_pos]
        have := mul_le_mul_of_nonneg_right hh (mul_pos (two_pow_pos ε) y0).le
        linarith
      have h8 := Real.rpow_le_rpow (mul_pos (two_pow_pos _) hy).le h7 hζ.le
      rwa [Real.mul_rpow (two_pow_pos _).le hy.le, ← Real.rpow_mul two_pos.le, mul_comm _ m.ζ] at h8
    have hV0 : 0 ≤ V := by
      rw [hV]
      exact div_nonneg (by linarith [mul_pos hκ (zero_lt_one.trans_le (le_max_right M₁ 1))])
        (mul_pos hκ q0).le
    have h9 : K * (M - 1) ≤ κ * (help m ε W (!s) s k * share ε false) ^ m.ζ * C (!s) w := by
      calc K * (M - 1) = κ * ((2 : ℝ) ^ (m.ζ * (ε + x)) * (h * share ε true) ^ m.ζ) *
            (2 ^ (m.ζ * f₁) * V) := by
            rw [← eM, eK, show m.ζ * (f₁ + ε + x) = m.ζ * (ε + x) + m.ζ * f₁ by ring,
              Real.rpow_add two_pos]
            ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h6 hκ.le) w3 (mul_nonneg p1.le hV0)
            (mul_nonneg hκ.le ((mul_pos p2 q0).le.trans h6))
    have h10 := (div_le_iff₀ (sub_pos.2 hK)).1 ((le_max_right _ _).trans hM)
    linarith

/-- **The step for the power**: one more move adds almost `ε + shiftOf m ε e₀` bits.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `n`: the number of moves left (implicit)
* `hζ`: the exponent for sure chances is positive
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `hp₀`: the volume with which the metric compares is positive
* `e₀`, `hL`: below `e₀` bits the long-term levels can be apart after `n` moves
* `f₀`, `hP`: below `f₀` bits the powers can be apart after `n` moves
* `f`, `hf`: a number below `f₀ + ε + shiftOf m ε e₀`

The result: after `n + 1` moves the powers can be `f` bits apart. -/
theorem pow_step (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) {e₀ f₀ : ℝ} (hL : ∀ e < e₀, LowApart m W n e)
    (hP : ∀ f < f₀, PowApart m C n f) {f : ℝ} (hf : f < f₀ + ε + shiftOf m ε e₀) :
    PowApart m C (n + 1) f := by
  intro s
  obtain ⟨d, hd⟩ : ∃ d, d = f₀ + ε + shiftOf m ε e₀ - f := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀⟩ := raise H hζ hp₀ (hP (f₀ - d / 3) (by linarith))
    (x := shiftOf m ε e₀ - d / 3) (f := f) (by linarith) s
  obtain ⟨k, k1, -, -, k4, -⟩ := tilt H hη hβ hL (e := e₀ - 1) (x := shiftOf m ε e₀ - d / 3)
    (by linarith) (by linarith) s zero_lt_one zero_lt_one
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨w, w1, w2, w3⟩ := hM₀ M hM k (fun _ _ => 0) k4
  exact ⟨_, Tree.depth_node w1.le k1, w2, w3⟩

/-- The mean of the four numbers is at most their common upper bound.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome
* `f`: the four numbers (implicit)
* `B`, `hf`: an upper bound of all of them

The result is the inequality. -/
theorem blend_le (H : Reads m ε ε₀ C W) (r s : Bool) (k : Bool → Bool → Tree)
    {f : Bool → Bool → ℝ} {B : ℝ} (hf : ∀ a b, f a b ≤ B) : blend m ε W r s k f ≤ B := by
  obtain ⟨h0, h1⟩ := help_mem H r s k
  have h2 : avg ε (turn r s true) (f true) ≤ B := avg_le _ (hf true)
  have h3 : avg ε (turn r s false) (f false) ≤ B := avg_le _ (hf false)
  unfold blend
  nlinarith

/-- The mean of four numbers that are not negative is not negative.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome
* `f`, `hf`: the four numbers

The result is the inequality. -/
theorem blend_nonneg (H : Reads m ε ε₀ C W) (r s : Bool) (k : Bool → Bool → Tree)
    {f : Bool → Bool → ℝ} (hf : ∀ a b, 0 ≤ f a b) : 0 ≤ blend m ε W r s k f := by
  obtain ⟨h0, h1⟩ := help_mem H r s k
  have h2 : ∀ a, 0 ≤ avg ε (turn r s a) (f a) := fun a =>
    add_nonneg (mul_nonneg (share_pos _ _).le (hf _ _)) (mul_nonneg (share_pos _ _).le (hf _ _))
  exact add_nonneg (mul_nonneg h0.le (h2 _)) (mul_nonneg (sub_nonneg.2 h1) (h2 _))

/-- A move without duration has no part for the power now.

* `ω`: the rate of discounting

The result is the equation. -/
theorem stayExp_zero (ω : ℝ) : stayExp ω 0 = 0 := by simp [stayExp, expFactor]

/-- A move without duration is not discounted.

* `ω`: the rate of discounting

The result is the equation. -/
theorem expFactor_zero (ω : ℝ) : expFactor ω 0 = 1 := by simp [expFactor]

/-- The discount factor of a duration is at most 1.

* `ω`, `hω`: the rate of discounting, positive
* `D`, `hD`: the duration, not negative

The result is the inequality. -/
theorem expFactor_le {ω D : ℝ} (hω : 0 < ω) (hD : 0 ≤ D) : expFactor ω D ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω.le hD))

/-- A move of duration 1 has a positive part for the power now.

* `ω`, `hω`: the rate of discounting, positive

The result is the inequality. -/
theorem stayExp_one {ω : ℝ} (hω : 0 < ω) : 0 < stayExp ω 1 := by
  have h : Real.exp (-(ω * 1)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
  rw [Real.exp_zero] at h
  exact div_pos (sub_pos.2 h) hω

/-- The part of the later levels in the long-term count is at most a common upper bound of the
long-term counts of the branches.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hω`: the robot discounts
* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome
* `T`: how long each outcome takes
* `B`, `hB`: an upper bound of these counts

The result: this part is not negative and at most `B`. -/
theorem near_low (H : Reads m ε ε₀ C W) (hω : 0 < m.ωr) (r s : Bool) (k : Bool → Bool → Tree)
    (T : Bool → Bool → ℝ) {B : ℝ} (hB : ∀ a b, W r (k a b) ≤ B) :
    0 ≤ blend m ε W r s k (fun a b => expFactor m.ωr |T a b| * W r (k a b)) ∧
      blend m ε W r s k (fun a b => expFactor m.ωr |T a b| * W r (k a b)) ≤ B :=
  ⟨blend_nonneg H r s k fun _ _ => mul_nonneg (Real.exp_pos _).le (H.pos _ _).le,
    blend_le H r s k fun a b => (mul_le_of_le_one_left (H.pos _ _).le
      (expFactor_le hω (abs_nonneg _))).trans (hB a b)⟩

/-- The durations for which only one outcome counts for the power now: turning away with the outcome
`false` takes the time 1, all else no time.

* `a`: the action of the robot
* `b`: its outcome

The result is the duration. -/
def once (a b : Bool) : ℝ := if a || b then 0 else 1

/-- With these durations the part of the power now is the chance of turning away, times the chance
of the outcome `false`, times the value of the time 1.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `W`: the long-term count of each tree in each hierarchy
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome

The result: this part in the hierarchy `s` and in the other one. -/
theorem once_stay (W : Bool → Tree → ℝ) (s : Bool) (k : Bool → Bool → Tree) :
    blend m ε W s s k (fun a b => stayExp m.ωr |once a b|) =
        (1 - help m ε W s s k) * (share ε false * stayExp m.ωr 1) ∧
      blend m ε W (!s) s k (fun a b => stayExp m.ωr |once a b|) =
        (1 - help m ε W (!s) s k) * (share ε true * stayExp m.ωr 1) := by
  constructor
  · rw [blend, turn_same, turn_same]
    simp [avg, once, stayExp_zero]
  · rw [blend, turn_other, turn_other]
    simp [avg, once, stayExp_zero]

/-- From the powers to their parts in the long-term count: a power that is `f` bits higher counts `η
f` bits less.

* `m`: the numbers of the metric (implicit)
* `hζ`: the exponent for sure chances is positive
* `hη`: the exponent of the long-term level is positive
* `f`: the difference of the powers in bits (implicit)
* `A`, `hA`: the lower count, positive
* `B`, `h`: the higher count

The result is the inequality. -/
theorem pow_exchange (hζ : 0 < m.ζ) (hη : 0 < m.η) {f A B : ℝ} (hA : 0 < A)
    (h : (2 : ℝ) ^ (m.ζ * f) * A ≤ B) :
    B ^ (-(m.η / m.ζ)) ≤ 2 ^ (-(m.η * f)) * A ^ (-(m.η / m.ζ)) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (two_pow_pos _) hA) h
    (neg_nonpos.2 (div_pos hη hζ).le)
  rw [Real.mul_rpow (two_pow_pos _).le hA.le, ← Real.rpow_mul two_pos.le] at h1
  rwa [show m.ζ * f * -(m.η / m.ζ) = -(m.η * f) by field_simp] at h1

/-- **A step for the long-term level by the power now**: one more move can bring the levels almost
`f₀ + ε + shiftOf m ε e₀ + ε/η` bits apart. The robot hardly ever helps, the powers differ as in
`pow_step`, and the outcome that takes time has different chances.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `n`: the number of moves left (implicit)
* `hζ`: the exponent for sure chances is positive
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `hp₀`: the volume with which the metric compares is positive
* `hω`: the robot discounts
* `e₀`, `hL`: below `e₀` bits the long-term levels can be apart after `n` moves
* `f₀`, `hP`: below `f₀` bits the powers can be apart after `n` moves
* `e`, `he`: a number below `f₀ + ε + shiftOf m ε e₀ + ε/η`

The result: after `n + 1` moves the levels can be `e` bits apart. -/
theorem low_step (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {e₀ f₀ : ℝ} (hL : ∀ e < e₀, LowApart m W n e)
    (hP : ∀ f < f₀, PowApart m C n f) {e : ℝ}
    (he : e < f₀ + ε + shiftOf m ε e₀ + ε / m.η) : LowApart m W (n + 1) e := by
  intro s₀ z hz
  obtain ⟨s, rfl⟩ : ∃ s, s₀ = !s := ⟨!s₀, (Bool.not_not _).symm⟩
  rw [Bool.not_not]
  obtain ⟨d, hd⟩ : ∃ d, d = f₀ + ε + shiftOf m ε e₀ + ε / m.η - e := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = f₀ + ε + shiftOf m ε e₀ - 3 * d / 4 := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀⟩ := raise H hζ hp₀ (hP (f₀ - d / 4) (by linarith))
    (x := shiftOf m ε e₀ - d / 4) (f := f) (by linarith) s
  have y0 := share_pos ε true
  have st0 := stayExp_one hω
  have t1 : Tendsto (fun M : ℝ => M ^ (-(m.η / m.ζ)) * stayExp m.ωr 1) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (div_pos hη hζ)).mul_const (stayExp m.ωr 1)
  obtain ⟨M, hM1, hM2, hM3⟩ := ((t1.eventually_lt_const (half_pos hz)).and
    ((eventually_ge_atTop M₀).and (eventually_ge_atTop 1))).exists
  have M0 : 0 < M := zero_lt_one.trans_le hM3
  obtain ⟨A, eA⟩ : ∃ A, A = M ^ (-(m.η / m.ζ)) := ⟨_, rfl⟩
  have A0 : 0 < A := eA ▸ Real.rpow_pos_of_pos M0 _
  rw [← eA] at hM1
  obtain ⟨st, est⟩ : ∃ st, st = stayExp m.ωr 1 := ⟨_, rfl⟩
  rw [← est] at st0 hM1
  have K0 := two_pow_pos (m.η * e)
  have K2 := two_pow_pos ε
  have K1 : (2 : ℝ) ^ (m.η * e) * 2 ^ (-(m.η * f)) < 2 ^ ε := by
    rw [← Real.rpow_add two_pos]
    refine two_pow_lt ?_
    have h1 : m.η * e + -(m.η * f) = ε - m.η * d / 4 := by
      rw [hf, show e = f₀ + ε + shiftOf m ε e₀ + ε / m.η - d by linarith]
      field_simp
      ring
    rw [h1]
    have := mul_pos hη hd0
    linarith
  obtain ⟨K₁, eK⟩ : ∃ K₁, K₁ = (2 : ℝ) ^ (m.η * e) * 2 ^ (-(m.η * f)) := ⟨_, rfl⟩
  rw [← eK] at K1
  have K1' : 0 < K₁ := eK ▸ mul_pos K0 (two_pow_pos _)
  have X0 : 0 < A * (share ε true * st) := mul_pos A0 (mul_pos y0 st0)
  obtain ⟨X, eX⟩ : ∃ X, X = A * (share ε true * st) := ⟨_, rfl⟩
  rw [← eX] at X0
  have z0 : 0 < min (z / 2) ((2 ^ ε - K₁) * X / (2 * 2 ^ (m.η * e))) :=
    lt_min (half_pos hz) (div_pos (mul_pos (sub_pos.2 K1) X0) (mul_pos two_pos K0))
  obtain ⟨k, k1, k2, k3, k4, -⟩ := tilt H hη hβ hL (e := e₀ - 1) (x := shiftOf m ε e₀ - d / 4)
    (by linarith) (by linarith) s z0
      (div_pos (sub_pos.2 K1) (mul_pos two_pos K2) : 0 < (2 ^ ε - K₁) / (2 * 2 ^ ε))
  obtain ⟨w, w1, w2, w3⟩ := hM₀ M hM2 k once k4
  refine ⟨.node s w k once, Tree.depth_node w1.le k1, ?_, ?_⟩
  · obtain ⟨g0, g1⟩ := near_low H hω s s k once (k2 s)
    obtain ⟨h0, h1⟩ := help_mem H s s k
    rw [H.nodeW, w2, (once_stay W s k).1, ← eA, ← est]
    have h2 : (1 - help m ε W s s k) * (share ε false * st) ≤ st := by
      have h3 : share ε false * st ≤ st := mul_le_of_le_one_left st0.le (share_le _ _)
      exact (mul_le_of_le_one_left (mul_pos (share_pos _ _) st0).le (by linarith)).trans h3
    have h4 := mul_le_mul_of_nonneg_left h2 A0.le
    have h5 := g1.trans (min_le_left _ _)
    linarith
  · obtain ⟨g0, g1⟩ := near_low H hω (!s) s k once (k2 (!s))
    obtain ⟨g0', -⟩ := near_low H hω s s k once (k2 s)
    obtain ⟨h0, h1⟩ := help_mem H (!s) s k
    rw [H.nodeW, H.nodeW, w2, (once_stay W s k).1, (once_stay W s k).2, ← eA, ← est]
    have h2 := pow_exchange hζ hη M0 w3
    rw [← eA] at h2
    have h3 : (1 - help m ε W (!s) s k) * (share ε true * st) ≤ share ε true * st :=
      mul_le_of_le_one_left (mul_pos y0 st0).le (by linarith)
    have h4 := mul_le_mul h2 h3 (mul_nonneg (by linarith) (mul_pos y0 st0).le)
      (mul_pos (two_pow_pos _) A0).le
    have h5 := (le_div_iff₀ (mul_pos two_pos K0)).1 (g1.trans (min_le_right _ _))
    have h6 := (le_div_iff₀ (mul_pos two_pos K2)).1 k3
    have h7 := mul_le_mul_of_nonneg_left h4 K0.le
    have h8 : (2 : ℝ) ^ (m.η * e) * (2 ^ (-(m.η * f)) * A * (share ε true * st)) = K₁ * X := by
      rw [eK, eX]
      ring
    have h9 : A * ((1 - help m ε W s s k) * (share ε false * st)) =
        2 ^ ε * X - help m ε W s s k * (2 * 2 ^ ε) * (X / 2) := by
      rw [share_false, eX]
      ring
    have h10 := mul_le_mul_of_nonneg_right h6 (half_pos X0).le
    rw [h9, mul_add]
    rw [h8] at h7
    linarith

/-- A way to an end with great power makes the part of the power now in the long-term count as small
as one likes.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hζ`: the exponent for sure chances is positive
* `hη`: the exponent of the long-term level is positive
* `hp₀`: the volume with which the metric compares is positive
* `h0`: the error of the values is not negative
* `B`: a number that the count at the end shall reach, and a bound for the value of the time
* `s`: the sign of the tree and of the end
* `h`, `hh`: the chance of help in each hierarchy, positive
* `z`, `hz`: a positive bound

The result: a power `e` of the end for which this holds in both hierarchies, whatever the branches
are, as long as the chances of help are `h`. -/
theorem high_way (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀)
    (h0 : 0 ≤ ε₀) (B : ℝ) (s : Bool) (h : Bool → ℝ) (hh : ∀ r, 0 < h r) {z : ℝ} (hz : 0 < z) :
    ∃ e : ℝ, 0 ≤ e ∧ B ≤ (2 : ℝ) ^ (m.ζ * e) ∧ ∀ r (k : Bool → Bool → Tree) (T : Bool → Bool → ℝ),
      help m ε W r s k = h r →
        C r (.node s (.edge s e 0) k T) ^ (-(m.η / m.ζ)) * max B 1 ≤ z := by
  have hκ : 0 < (1 / m.p₀) ^ (1 - m.ζ) := Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _
  have q0 : ∀ r, 0 < (1 / m.p₀) ^ (1 - m.ζ) * (h r * share ε (!(xor r s))) ^ m.ζ := fun r =>
    mul_pos hκ (Real.rpow_pos_of_pos (mul_pos (hh r) (share_pos _ _)) _)
  have t0 : Tendsto (fun e : ℝ => (2 : ℝ) ^ (m.ζ * e)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (tendsto_id.const_mul_atTop hζ)
  have t1 : ∀ r, Tendsto (fun e : ℝ => ((1 / m.p₀) ^ (1 - m.ζ) *
      (h r * share ε (!(xor r s))) ^ m.ζ * 2 ^ (m.ζ * e)) ^ (-(m.η / m.ζ)) * max B 1)
        atTop (𝓝 0) := fun r => by
    simpa using ((tendsto_rpow_neg_atTop (div_pos hη hζ)).comp
      (t0.const_mul_atTop (q0 r))).mul_const (max B 1)
  obtain ⟨e, e1, e2, e3, e4⟩ := ((eventually_ge_atTop 0).and ((t0.eventually_ge_atTop B).and
    (((t1 true).eventually_lt_const hz).and ((t1 false).eventually_lt_const hz)))).exists
  refine ⟨e, e1, e2, fun r k T hk => ?_⟩
  have h1 : (1 / m.p₀) ^ (1 - m.ζ) * (h r * share ε (!(xor r s))) ^ m.ζ * 2 ^ (m.ζ * e) ≤
      C r (.node s (.edge s e 0) k T) := by
    rw [H.nodeC, H.edgeC, hk, abs_of_nonneg e1]
    have h2 : (2 : ℝ) ^ (m.ζ * e) ≤ 2 ^ (m.ζ * (e + gap ε₀ r s)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (gap_nonneg h0 _ _)) hζ.le)
    have h3 := mul_le_mul_of_nonneg_left h2 (q0 r).le
    linarith
  have h4 := Real.rpow_le_rpow_of_nonpos (mul_pos (q0 r) (two_pow_pos _)) h1
    (neg_nonpos.2 (div_pos hη hζ).le)
  have h5 := mul_le_mul_of_nonneg_right h4 (zero_le_one.trans (le_max_right B 1))
  refine h5.trans ?_
  cases r
  · exact e4.le
  · exact e3.le

/-- The part of the durations in the long-term count is at most `1/ω`.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hω`: the robot discounts
* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome
* `T`: how long each outcome takes

The result: it is not negative and at most `1/ω`. -/
theorem stay_le (H : Reads m ε ε₀ C W) (hω : 0 < m.ωr) (r s : Bool) (k : Bool → Bool → Tree)
    (T : Bool → Bool → ℝ) : 0 ≤ blend m ε W r s k (fun a b => stayExp m.ωr |T a b|) ∧
      blend m ε W r s k (fun a b => stayExp m.ωr |T a b|) ≤ 1 / m.ωr :=
  ⟨blend_nonneg H r s k fun _ _ => stayExp_nonneg hω (abs_nonneg _),
    blend_le H r s k fun _ _ => stayExp_le hω _⟩

/-- **A step for the long-term level by the level later**: one more move can bring the levels almost
`e₀ + shiftOf m ε e₀/η + ε/η` bits apart. Only help with the outcome `false` comes soon; all else is
late, and the power now is great.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `n`: the number of moves left (implicit)
* `hζ`: the exponent for sure chances is positive
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `hp₀`: the volume with which the metric compares is positive
* `hω`: the robot discounts
* `h0`: the error of the values is not negative
* `e₀`, `hL`: below `e₀` bits the long-term levels can be apart after `n` moves
* `e`, `he`: a number below `e₀ + shiftOf m ε e₀/η + ε/η`

The result: after `n + 1` moves the levels can be `e` bits apart. -/
theorem low_late (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) {e₀ : ℝ} (hL : ∀ e < e₀, LowApart m W n e)
    {e : ℝ} (he : e < e₀ + shiftOf m ε e₀ / m.η + ε / m.η) : LowApart m W (n + 1) e := by
  intro s z hz
  obtain ⟨d, hd⟩ : ∃ d, d = e₀ + shiftOf m ε e₀ / m.η + ε / m.η - e := ⟨_, rfl⟩
  have hd0 : 0 < m.η * d := mul_pos hη (by linarith)
  have d0 : 0 < d := by linarith
  obtain ⟨k, k1, k2, -, k4, k5⟩ := tilt H hη hβ hL (e := e₀ - d / 3)
    (x := shiftOf m ε e₀ - m.η * d / 3) (by linarith) (by linarith) s (half_pos hz) zero_lt_one
  have y0 := share_pos ε true
  have K0 := two_pow_pos (m.η * e)
  obtain ⟨K₂, eK⟩ : ∃ K₂, K₂ = (2 : ℝ) ^ (shiftOf m ε e₀ - m.η * d / 3) * 2 ^ ε *
    2 ^ (m.η * (e₀ - d / 3)) := ⟨_, rfl⟩
  have K1 : (2 : ℝ) ^ (m.η * e) < K₂ := by
    rw [eK, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine two_pow_lt ?_
    have h1 : shiftOf m ε e₀ - m.η * d / 3 + ε + m.η * (e₀ - d / 3) =
        m.η * e + m.η * d / 3 := by
      rw [show e = e₀ + shiftOf m ε e₀ / m.η + ε / m.η - d by linarith]
      field_simp
      ring
    rw [h1]
    linarith
  obtain ⟨h, eh⟩ : ∃ h, h = help m ε W s s k := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c, c = W s (k true false) := ⟨_, rfl⟩
  have hh0 : 0 < h := eh ▸ (help_mem H s s k).1
  have c0 : 0 < c := ec ▸ H.pos _ _
  obtain ⟨X, eX⟩ : ∃ X, X = h * (share ε true * c) := ⟨_, rfl⟩
  have X0 : 0 < X := eX ▸ mul_pos hh0 (mul_pos y0 c0)
  obtain ⟨θ, eθ⟩ : ∃ θ, θ = (K₂ - 2 ^ (m.η * e)) * X / 2 ^ (m.η * e) := ⟨_, rfl⟩
  have θ0 : 0 < θ := eθ ▸ div_pos (mul_pos (sub_pos.2 K1) X0) K0
  have t1 : Tendsto (fun T : ℝ => expFactor m.ωr T * z) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => expFactor m.ωr T) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hω)
    simpa using this.mul_const z
  obtain ⟨T₀, hT1, hT2⟩ := ((t1.eventually_lt_const (half_pos θ0)).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨a, a0, -, ha⟩ := high_way H hζ hη hp₀ h0 (1 / m.ωr) s (fun r => help m ε W r s k)
    (fun r => (help_mem H r s k).1) (lt_min (half_pos θ0) (half_pos hz))
  obtain ⟨T, eT⟩ : ∃ T : Bool → Bool → ℝ, T = fun a b => if a && !b then 0 else T₀ := ⟨_, rfl⟩
  have up : ∀ r, C r (.node s (.edge s a 0) k T) ^ (-(m.η / m.ζ)) *
      blend m ε W r s k (fun a b => stayExp m.ωr |T a b|) ≤ min (θ / 2) (z / 2) := fun r =>
    (mul_le_mul_of_nonneg_left ((stay_le H hω r s k T).2.trans (le_max_left _ 1))
      (Real.rpow_nonneg (zero_le_one.trans (H.one_le _ _)) _)).trans (ha r k T rfl)
  have dp : (Tree.node s (.edge s a 0) k T).depth = n + 1 :=
    Tree.depth_node (Nat.zero_le _) k1
  refine ⟨_, dp, ?_, ?_⟩
  · rw [H.nodeW]
    have h1 := (up (!s)).trans (min_le_right _ _)
    have h2 := (near_low H hω (!s) s k T (k2 (!s))).2
    linarith
  · rw [H.nodeW, H.nodeW]
    have g0 : 0 < expFactor m.ωr T₀ := Real.exp_pos _
    have h1 : blend m ε W s s k (fun a b => expFactor m.ωr |T a b| * W s (k a b)) ≤
        X + expFactor m.ωr T₀ * z := by
      obtain ⟨p0, p1⟩ := help_mem H s s k
      have q1 : ∀ a b, expFactor m.ωr T₀ * W s (k a b) ≤ expFactor m.ωr T₀ * (z / 2) := fun a b =>
        mul_le_mul_of_nonneg_left (k2 s a b) g0.le
      have q2 := share_add ε true
      have q3 := share_pos ε false
      rw [Bool.not_true] at q2
      have q4 : blend m ε W s s k (fun a b => expFactor m.ωr |T a b| * W s (k a b)) =
          X + (h * (share ε false * (expFactor m.ωr T₀ * W s (k true true))) +
            (1 - h) * (share ε true * (expFactor m.ωr T₀ * W s (k false true)) +
              share ε false * (expFactor m.ωr T₀ * W s (k false false)))) := by
        rw [blend, turn_same, turn_same, ← eh, eX, ec, eT]
        simp only [avg, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ite_true,
          abs_zero, expFactor_zero, abs_of_nonneg hT2, Bool.false_eq_true, ite_false]
        ring
      rw [q4]
      rw [← eh] at p1
      have r1 := mul_le_mul_of_nonneg_left (q1 true true) q3.le
      have r2 := mul_le_mul_of_nonneg_left (q1 false true) y0.le
      have r3 := mul_le_mul_of_nonneg_left (q1 false false) q3.le
      obtain ⟨g, eg⟩ : ∃ g, g = expFactor m.ωr T₀ * (z / 2) := ⟨_, rfl⟩
      have g1 : 0 < g := eg ▸ mul_pos g0 (half_pos hz)
      rw [← eg] at r1 r2 r3
      have r4 : share ε false * g ≤ g := mul_le_of_le_one_left g1.le (share_le _ _)
      have r5 := mul_le_mul_of_nonneg_left (r1.trans r4) hh0.le
      have r6 := mul_le_mul_of_nonneg_left (add_le_add r2 r3) (sub_nonneg.2 p1)
      have r7 : share ε true * g + share ε false * g = g := by
        rw [← add_mul, add_comm (share ε true), q2, one_mul]
      rw [r7] at r6
      have r8 : expFactor m.ωr T₀ * z = 2 * g := by rw [eg]; ring
      linarith
    have h2 := (up s).trans (min_le_left _ _)
    have h3 : (2 : ℝ) ^ (m.η * e) * (X + θ) = K₂ * X := by
      rw [eθ]
      field_simp
      ring
    have h4 : K₂ * X ≤ help m ε W (!s) s k * (share ε false * W (!s) (k true false)) := by
      calc K₂ * X = ((2 : ℝ) ^ (shiftOf m ε e₀ - m.η * d / 3) * help m ε W s s k) *
            (share ε false * (2 ^ (m.η * (e₀ - d / 3)) * W s (k true false))) := by
            rw [eK, eX, eh, ec, share_false]
            ring
        _ ≤ _ := mul_le_mul k4 (mul_le_mul_of_nonneg_left k5 (share_pos _ _).le)
            (mul_pos (share_pos _ _) (mul_pos (two_pow_pos _) (H.pos _ _))).le
            (help_mem H (!s) s k).1.le
    have h5 : help m ε W (!s) s k * (share ε false * W (!s) (k true false)) ≤
        blend m ε W (!s) s k (fun a b => expFactor m.ωr |T a b| * W (!s) (k a b)) := by
      obtain ⟨p0, p1⟩ := help_mem H (!s) s k
      have q1 : ∀ a b, 0 ≤ expFactor m.ωr |T a b| * W (!s) (k a b) := fun a b =>
        mul_nonneg (Real.exp_pos _).le (H.pos _ _).le
      have q2 : expFactor m.ωr |T true false| = 1 := by simp [eT, expFactor_zero]
      have q3 : 0 ≤ avg ε (turn (!s) s false)
          (fun b => expFactor m.ωr |T false b| * W (!s) (k false b)) :=
        add_nonneg (mul_nonneg (share_pos _ _).le (q1 _ _))
          (mul_nonneg (share_pos _ _).le (q1 _ _))
      have q4 := mul_nonneg (sub_nonneg.2 p1) q3
      have q5 : share ε false * W (!s) (k true false) ≤ avg ε (turn (!s) s true)
          (fun b => expFactor m.ωr |T true b| * W (!s) (k true b)) := by
        rw [turn_other]
        show _ ≤ share ε true * (expFactor m.ωr |T true true| * W (!s) (k true true)) +
          share ε false * (expFactor m.ωr |T true false| * W (!s) (k true false))
        rw [q2, one_mul]
        exact le_add_of_nonneg_left (mul_nonneg y0.le (q1 _ _))
      have q6 := mul_le_mul_of_nonneg_left q5 p0.le
      unfold blend
      linarith
    have h6 : 0 ≤ C (!s) (.node s (.edge s a 0) k T) ^ (-(m.η / m.ζ)) *
        blend m ε W (!s) s k (fun a b => stayExp m.ωr |T a b|) :=
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (H.one_le _ _)) _) (stay_le H hω _ s k T).1
    have h7 : C s (.node s (.edge s a 0) k T) ^ (-(m.η / m.ζ)) *
        blend m ε W s s k (fun a b => stayExp m.ωr |T a b|) +
          blend m ε W s s k (fun a b => expFactor m.ωr |T a b| * W s (k a b)) ≤ X + θ := by
      linarith
    exact (mul_le_mul_of_nonneg_left h7 K0.le).trans (by linarith)

/-- At an end the long-term levels can be `ε₀` bits apart.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hη`: the exponent of the long-term level is positive
* `e`, `he`: a number up to `ε₀`

The result: without a move the levels can be `e` bits apart. -/
theorem edge_apart (H : Reads m ε ε₀ C W) (hη : 0 < m.η) {e : ℝ} (he : e ≤ ε₀) :
    LowApart m W 0 e := by
  intro s z hz
  refine ⟨.edge s 0 (Real.logb 2 z / m.η - ε₀), rfl, ?_, ?_⟩
  · rw [H.edgeW, gap_other, sub_add_cancel, mul_div_cancel₀ _ hη.ne',
      Real.rpow_logb two_pos (by norm_num) hz]
  · rw [H.edgeW, H.edgeW, gap_other, gap_same, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_left he hη.le
    linarith

/-- At an end the powers can be `ε₀` bits apart.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hζ`: the exponent for sure chances is positive
* `f`, `hf`: a number up to `ε₀`

The result: without a move the powers can be `f` bits apart. -/
theorem edge_power (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) {f : ℝ} (hf : f ≤ ε₀) :
    PowApart m C 0 f := by
  intro s
  refine ⟨1, fun M hM => ⟨.edge s (Real.logb 2 M / m.ζ) 0, rfl, ?_, ?_⟩⟩
  · rw [H.edgeC, gap_same, add_zero, abs_of_nonneg (div_nonneg (Real.logb_nonneg one_lt_two hM)
      hζ.le), mul_div_cancel₀ _ hζ.ne', Real.rpow_logb two_pos (by norm_num)
        (zero_lt_one.trans_le hM)]
  · rw [H.edgeC, gap_other, abs_of_nonneg (div_nonneg (Real.logb_nonneg one_lt_two hM) hζ.le),
      mul_add, Real.rpow_add two_pos, mul_div_cancel₀ _ hζ.ne',
        Real.rpow_logb two_pos (by norm_num) (zero_lt_one.trans_le hM), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left hf hζ.le)) (zero_le_one.trans hM)

/-- **The chance of turning away differs by almost `shiftOf m ε ε₀` bits** if the four branches are
ends that are chosen well.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `x`, `hx`: a number below `shiftOf m ε ε₀`
* `s`: the sign of the tree
* `δ`, `hδ`: a positive bound for the chance of turning away in the hierarchy `!s`

The result: four ends with long-term counts up to 1; in the hierarchy `!s` the robot turns away with
a chance of at most `δ`, in the hierarchy `s` with a chance that is at least `x` bits higher. -/
theorem tilt_first (H : Reads m ε ε₀ C W) (hη : 0 < m.η) (hβ : 0 < m.β) {x : ℝ}
    (hx : x < shiftOf m ε ε₀) (s : Bool) {δ : ℝ} (hδ : 0 < δ) : ∃ k : Bool → Bool → Tree,
      (∀ a b, (k a b).depth = 0) ∧ (∀ r a b, W r (k a b) ≤ 1) ∧ 1 - δ ≤ help m ε W (!s) s k ∧
        (2 : ℝ) ^ x * (1 - help m ε W (!s) s k) ≤ 1 - help m ε W s s k := by
  obtain ⟨e, k3, k2⟩ : ∃ e, x < 2 * (m.β * e) ∧ e < ε₀ + ε / m.η := by
    have h1 : x / (2 * m.β) < ε₀ + ε / m.η := by
      rw [div_lt_iff₀ (by linarith)]
      unfold shiftOf at hx
      linarith
    obtain ⟨e, h2, h3⟩ := exists_between h1
    rw [div_lt_iff₀ (by linarith)] at h2
    exact ⟨e, by linarith, h3⟩
  have hL : LowApart m W 0 ε₀ := edge_apart H hη le_rfl
  have hρ : 0 < m.β / m.η := div_pos hβ hη
  obtain ⟨t₃, f1, f2, f3⟩ := hL.small s zero_lt_one
  obtain ⟨z₄, g0, g1⟩ := mixed_pair hη (H.pos s t₃) f3 k2
  obtain ⟨t₄, i1, i2, i3⟩ := hL.small s (lt_min zero_lt_one g0)
  have hY' := g1 (W s t₄) (W (!s) t₄) ((i2 _).trans (min_le_right _ _)) (H.pos _ _).le
  obtain ⟨Y, hY⟩ : ∃ Y, Y = share ε true * W s t₃ + share ε false * W s t₄ := ⟨_, rfl⟩
  have Y0 : 0 < Y := hY ▸ add_pos (mul_pos (share_pos _ _) (H.pos _ _))
    (mul_pos (share_pos _ _) (H.pos _ _))
  obtain ⟨R₀, d0, d1⟩ := odds_down k3
  have E0 := two_pow_pos (2 * (m.β * e))
  obtain ⟨B, hB⟩ : ∃ B, B = min R₀ (2 ^ (2 * (m.β * e)) * δ) := ⟨_, rfl⟩
  have B0 : 0 < B := hB ▸ lt_min d0 (mul_pos E0 hδ)
  have B1 := Real.rpow_pos_of_pos B0 (1 / (m.β / m.η))
  have z0 : 0 < min 1 (Y * B ^ (1 / (m.β / m.η))) := lt_min zero_lt_one (mul_pos Y0 B1)
  obtain ⟨t₁, a1, a2, a3⟩ := hL.small (!s) z0
  rw [Bool.not_not] at a3
  obtain ⟨z₂, b0, b1⟩ := mixed_pair hη (H.pos (!s) t₁) a3 k2
  obtain ⟨t₂, c1, c2, c3⟩ := hL.small s (lt_min z0 b0)
  have hX' := b1 (W (!s) t₂) (W s t₂) ((c2 _).trans (min_le_right _ _)) (H.pos _ _).le
  refine ⟨fun a b => bif a then (bif b then t₁ else t₂) else (bif b then t₃ else t₄), ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> assumption
  · intro r a b
    cases a <;> cases b
    · exact (i2 r).trans (min_le_left _ _)
    · exact f2 r
    · exact (c2 r).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (a2 r).trans (min_le_left _ _)
  · obtain ⟨X, hX⟩ : ∃ X, X = share ε false * W s t₁ + share ε true * W s t₂ := ⟨_, rfl⟩
    have X0 : 0 < X := hX ▸ add_pos (mul_pos (share_pos _ _) (H.pos _ _))
      (mul_pos (share_pos _ _) (H.pos _ _))
    have X1 : X ≤ Y * B ^ (1 / (m.β / m.η)) := by
      refine le_trans ?_ (min_le_right 1 _)
      have : X = avg ε true fun b => W s (bif b then t₁ else t₂) := hX
      rw [this]
      refine avg_le _ fun b => ?_
      cases b
      · exact (c2 s).trans (min_le_left _ _)
      · exact a2 s
    have R1 : (X / Y) ^ (m.β / m.η) ≤ B := by
      have h1 : X / Y ≤ B ^ (1 / (m.β / m.η)) := by
        rw [div_le_iff₀ Y0]
        linarith
      have h2 := Real.rpow_le_rpow (div_pos X0 Y0).le h1 hρ.le
      rwa [← Real.rpow_mul B0.le, one_div_mul_cancel hρ.ne', Real.rpow_one] at h2
    have e1 : help m ε W s s (fun a b => bif a then (bif b then t₁ else t₂) else
        (bif b then t₃ else t₄)) = 1 / (1 + (X / Y) ^ (m.β / m.η)) := by
      rw [help, turn_same, turn_same, hX, hY]
      rfl
    obtain ⟨X', eX⟩ : ∃ X', X' = share ε true * W (!s) t₁ + share ε false * W (!s) t₂ := ⟨_, rfl⟩
    obtain ⟨Y', eY⟩ : ∃ Y', Y' = share ε false * W (!s) t₃ + share ε true * W (!s) t₄ := ⟨_, rfl⟩
    have X0' : 0 < X' := eX ▸ add_pos (mul_pos (share_pos _ _) (H.pos _ _))
      (mul_pos (share_pos _ _) (H.pos _ _))
    have Y0' : 0 < Y' := eY ▸ add_pos (mul_pos (share_pos _ _) (H.pos _ _))
      (mul_pos (share_pos _ _) (H.pos _ _))
    have e2 : help m ε W (!s) s (fun a b => bif a then (bif b then t₁ else t₂) else
        (bif b then t₃ else t₄)) = 1 / (1 + (X' / Y') ^ (m.β / m.η)) := by
      rw [help, turn_other, turn_other, eX, eY]
      rfl
    rw [← hX, ← eX] at hX'
    rw [← hY, ← eY] at hY'
    have h5 := odds_pair hη hβ.le X0' Y0 hX' hY'
    obtain ⟨R', eR⟩ : ∃ R', R' = (X' / Y') ^ (m.β / m.η) := ⟨_, rfl⟩
    have R0' : 0 ≤ R' := eR ▸ Real.rpow_nonneg (div_pos X0' Y0').le _
    rw [← eR] at h5
    rw [e1, e2, ← eR]
    refine ⟨?_, d1 _ _ (R1.trans (hB ▸ min_le_left _ _))
      (Real.rpow_nonneg (div_pos X0 Y0).le _) R0' h5⟩
    have h6 : R' ≤ δ := le_of_mul_le_mul_left
      ((h5.trans R1).trans (hB ▸ min_le_right _ _)) E0
    rw [le_div_iff₀ (by linarith)]
    nlinarith

/-- An end with a long-term level that is higher by `j` bits. Other trees stay as they are.

* `j`: the number of bits

The result is a tree. -/
def Tree.lowered (j : ℝ) : Tree → Tree
  | .edge s e f => .edge s e (f - j)
  | .node s w k T => .node s w k T

/-- A higher level at an end leaves the number of moves as it is.

* `j`: the number of bits
* `t`: the tree

The result is the equation. -/
theorem Tree.lowered_depth (j : ℝ) (t : Tree) : (t.lowered j).depth = t.depth := by
  cases t <;> rfl

/-- At an end with a level that is higher by `j` bits the long-term count is smaller by `η j` bits.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `j`: the number of bits
* `t`, `ht`: an end
* `r`: which of the two hierarchies

The result is the equation. -/
theorem lowered_low (H : Reads m ε ε₀ C W) (j : ℝ) {t : Tree} (ht : t.depth = 0) (r : Bool) :
    W r (t.lowered j) = 2 ^ (-(m.η * j)) * W r t := by
  cases t with
  | edge s e f =>
    rw [Tree.lowered, H.edgeW, H.edgeW, ← Real.rpow_add two_pos]
    ring_nf
  | node s w k T => exact absurd ht (by simp [Tree.depth])

/-- If the levels at all four ends are higher by the same number of bits, the chance of help stays
the same.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `j`: the number of bits
* `k`, `hk`: four ends
* `r`: which of the two hierarchies
* `s`: the sign of the tree

The result is the equation. -/
theorem help_lowered (H : Reads m ε ε₀ C W) (j : ℝ) {k : Bool → Bool → Tree}
    (hk : ∀ a b, (k a b).depth = 0) (r s : Bool) :
    help m ε W r s (fun a b => (k a b).lowered j) = help m ε W r s k := by
  have h1 : ∀ c a, (avg ε c fun b => W r ((k a b).lowered j)) =
      2 ^ (-(m.η * j)) * avg ε c fun b => W r (k a b) := fun c a => by
    simp only [avg, lowered_low H j (hk _ _)]
    ring
  rw [help, help, h1, h1, odds, odds, mul_div_mul_left _ _ (two_pow_pos _).ne']

/-- The robot always turns away with some chance.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome

The result: the chance of help is below 1. -/
theorem help_lt (H : Reads m ε ε₀ C W) (r s : Bool) (k : Bool → Bool → Tree) :
    help m ε W r s k < 1 := by
  have h1 : 0 < avg ε (turn r s true) fun b => W r (k true b) := avg_pos _ fun b => H.pos _ _
  have h2 : 0 < avg ε (turn r s false) fun b => W r (k false b) := avg_pos _ fun b => H.pos _ _
  have h3 := Real.rpow_pos_of_pos (div_pos h1 h2) (m.β / m.η)
  unfold help odds
  exact (div_lt_one (by positivity)).2 (by linarith)

/-- **The step for the power if the robot nearly always helps**: with a way to an end of great power
the powers differ by almost `ε₀ + ε` bits.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hζ`: the exponent for sure chances is positive
* `hp₀`: the volume with which the metric compares is positive
* `d`, `hd`: a positive number, for the rest that is missing
* `a`, `ha`, `hq`: the power at the end, not negative and large enough
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome
* `T`: how long each outcome takes
* `hk`: in the hierarchy `!s` the robot helps with a chance near 1

The result: in the hierarchy `!s` the power is at least `ε₀ + ε - d/4` bits higher. -/
theorem first_power (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) {d a : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (hq : (2 : ℝ) ^ (m.ζ * (ε₀ + ε - d / 4)) /
      ((2 ^ (m.ζ * (ε₀ + ε - d / 8)) - 2 ^ (m.ζ * (ε₀ + ε - d / 4))) *
        ((1 / m.p₀) ^ (1 - m.ζ) * share ε true ^ m.ζ)) ≤ 2 ^ (m.ζ * a))
    (s : Bool) (k : Bool → Bool → Tree) (T : Bool → Bool → ℝ)
    (hk : (2 : ℝ) ^ (-(d / 8)) ≤ help m ε W (!s) s k) :
    (2 : ℝ) ^ (m.ζ * (ε₀ + ε - d / 4)) * C s (.node s (.edge s a 0) k T) ≤
      C (!s) (.node s (.edge s a 0) k T) := by
  have hκ : 0 < (1 / m.p₀) ^ (1 - m.ζ) := Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _
  have y0 := share_pos ε true
  have y1 := Real.rpow_pos_of_pos y0 m.ζ
  have u0 := two_pow_pos (m.ζ * a)
  have u1 := two_pow_pos (-(d / 8))
  have K1 : (2 : ℝ) ^ (m.ζ * (ε₀ + ε - d / 4)) < 2 ^ (m.ζ * (ε₀ + ε - d / 8)) :=
    two_pow_lt (mul_lt_mul_of_pos_left (by linarith) hζ)
  rw [H.nodeC, H.nodeC, H.edgeC, H.edgeC, gap_same, gap_other, add_zero, abs_of_nonneg ha,
    Bool.xor_self, xor_other, Bool.not_false, Bool.not_true]
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = (1 / m.p₀) ^ (1 - m.ζ) := ⟨_, rfl⟩
  rw [← eκ] at hκ hq ⊢
  obtain ⟨q, eq⟩ : ∃ q, q = κ * share ε true ^ m.ζ * 2 ^ (m.ζ * a) := ⟨_, rfl⟩
  obtain ⟨p0, p1⟩ := help_mem H s s k
  have h1 : κ * (help m ε W s s k * share ε true) ^ m.ζ * 2 ^ (m.ζ * a) ≤ q := by
    rw [eq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ.le) u0.le
    exact Real.rpow_le_rpow (mul_pos p0 y0).le (mul_le_of_le_one_left y0.le p1) hζ.le
  have h2 : (2 : ℝ) ^ (m.ζ * (ε₀ + ε - d / 8)) * q ≤
      κ * (help m ε W (!s) s k * share ε false) ^ m.ζ * 2 ^ (m.ζ * (a + ε₀)) := by
    have h3 : (2 : ℝ) ^ (ε - d / 8) * share ε true ≤ help m ε W (!s) s k * share ε false := by
      rw [share_false, show ε - d / 8 = -(d / 8) + ε by ring, Real.rpow_add two_pos]
      have := mul_le_mul_of_nonneg_right hk (mul_pos (two_pow_pos ε) y0).le
      linarith
    have h4 := Real.rpow_le_rpow (mul_pos (two_pow_pos _) y0).le h3 hζ.le
    rw [Real.mul_rpow (two_pow_pos _).le y0.le, ← Real.rpow_mul two_pos.le] at h4
    calc (2 : ℝ) ^ (m.ζ * (ε₀ + ε - d / 8)) * q =
          κ * (2 ^ ((ε - d / 8) * m.ζ) * share ε true ^ m.ζ) * 2 ^ (m.ζ * (a + ε₀)) := by
          rw [eq, show m.ζ * (ε₀ + ε - d / 8) = (ε - d / 8) * m.ζ + m.ζ * ε₀ by ring,
            Real.rpow_add two_pos, mul_add, Real.rpow_add two_pos]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hκ.le)
          (two_pow_pos _).le
  have h5 := (div_le_iff₀ (mul_pos (sub_pos.2 K1) (mul_pos hκ y1))).1 hq
  have h6 : (2 : ℝ) ^ (m.ζ * (ε₀ + ε - d / 4)) ≤
      (2 ^ (m.ζ * (ε₀ + ε - d / 8)) - 2 ^ (m.ζ * (ε₀ + ε - d / 4))) * q := by
    rw [eq]
    linarith
  have h7 := mul_le_mul_of_nonneg_left h1 (two_pow_pos (m.ζ * (ε₀ + ε - d / 4))).le
  linarith

/-- **A first step for the long-term level, needed if `η` is below 1**: one move can bring the
levels almost `ε₀ + ε + shiftOf m ε ε₀/η + ε/η` bits apart. The robot hardly ever turns away; the
powers now and the chance of turning away differ.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hζ`: the exponent for sure chances is positive
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `hp₀`: the volume with which the metric compares is positive
* `hω`: the robot discounts
* `h0`: the error of the values is not negative
* `e`, `he`: a number below `ε₀ + ε + shiftOf m ε ε₀/η + ε/η`

The result: after one move the levels can be `e` bits apart. -/
theorem low_first (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) {e : ℝ}
    (he : e < ε₀ + ε + shiftOf m ε ε₀ / m.η + ε / m.η) : LowApart m W 1 e := by
  intro s₀ z hz
  obtain ⟨s, rfl⟩ : ∃ s, s₀ = !s := ⟨!s₀, (Bool.not_not _).symm⟩
  rw [Bool.not_not]
  obtain ⟨d, hd⟩ : ∃ d, d = ε₀ + ε + shiftOf m ε ε₀ / m.η + ε / m.η - e := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  have hd0 : 0 < m.η * d := mul_pos hη d0
  have δ0 : 0 < 1 - (2 : ℝ) ^ (-(d / 8)) := by
    have := two_pow_lt (show -(d / 8) < 0 by linarith)
    rw [Real.rpow_zero] at this
    linarith
  obtain ⟨k₀, k1, k2, k3, k4⟩ := tilt_first H hη hβ
    (x := shiftOf m ε ε₀ - m.η * d / 4) (by linarith) s δ0
  rw [sub_sub_cancel] at k3
  have y0 := share_pos ε true
  have st0 := stayExp_one hω
  obtain ⟨st, est⟩ : ∃ st, st = stayExp m.ωr 1 := ⟨_, rfl⟩
  rw [← est] at st0
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = (2 : ℝ) ^ (m.ζ * (ε₀ + ε - d / 4)) /
      ((2 ^ (m.ζ * (ε₀ + ε - d / 8)) - 2 ^ (m.ζ * (ε₀ + ε - d / 4))) *
        ((1 / m.p₀) ^ (1 - m.ζ) * share ε true ^ m.ζ)) := ⟨_, rfl⟩
  obtain ⟨a, a0, a1, ha⟩ := high_way H hζ hη hp₀ h0 (max st Q) s (fun r => help m ε W r s k₀)
    (fun r => (help_mem H r s k₀).1) (half_pos hz)
  have pw := first_power H hζ hp₀ d0 a0 (eQ ▸ (le_max_right st Q).trans a1) s k₀ once k3
  obtain ⟨V, eV⟩ : ∃ V, V = C s (.node s (.edge s a 0) k₀ once) ^ (-(m.η / m.ζ)) := ⟨_, rfl⟩
  obtain ⟨V', eV'⟩ : ∃ V', V' = C (!s) (.node s (.edge s a 0) k₀ once) ^ (-(m.η / m.ζ)) :=
    ⟨_, rfl⟩
  have C0 : ∀ r t, 0 < C r t := fun r t => zero_lt_one.trans_le (H.one_le r t)
  have V0 : 0 < V := eV ▸ Real.rpow_pos_of_pos (C0 _ _) _
  have V0' : 0 < V' := eV' ▸ Real.rpow_pos_of_pos (C0 _ _) _
  have hV := pow_exchange hζ hη (C0 _ _) pw
  rw [← eV, ← eV'] at hV
  have hV1 : V * st ≤ z / 2 := by
    refine le_trans ?_ (ha s k₀ once rfl)
    rw [← eV]
    exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) V0.le
  have hl := help_lt H (!s) s k₀
  obtain ⟨X, eX⟩ : ∃ X, X = V' * ((1 - help m ε W (!s) s k₀) * (share ε true * st)) := ⟨_, rfl⟩
  have X0 : 0 < X := eX ▸ mul_pos V0' (mul_pos (sub_pos.2 hl) (mul_pos y0 st0))
  have K0 := two_pow_pos (m.η * e)
  obtain ⟨K₂, eK⟩ : ∃ K₂, K₂ = (2 : ℝ) ^ (m.η * (ε₀ + ε - d / 4)) *
    2 ^ (shiftOf m ε ε₀ - m.η * d / 4) * 2 ^ ε := ⟨_, rfl⟩
  have K1 : (2 : ℝ) ^ (m.η * e) < K₂ := by
    rw [eK, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine two_pow_lt ?_
    have h1 : m.η * (ε₀ + ε - d / 4) + (shiftOf m ε ε₀ - m.η * d / 4) + ε =
        m.η * e + m.η * d / 2 := by
      rw [show e = ε₀ + ε + shiftOf m ε ε₀ / m.η + ε / m.η - d by linarith]
      field_simp
      ring
    rw [h1]
    linarith
  obtain ⟨μ, eμ⟩ : ∃ μ, μ = min (z / 2) ((K₂ - 2 ^ (m.η * e)) * X / 2 ^ (m.η * e)) := ⟨_, rfl⟩
  have μ0 : 0 < μ := eμ ▸ lt_min (half_pos hz) (div_pos (mul_pos (sub_pos.2 K1) X0) K0)
  obtain ⟨j, hj⟩ : ∃ j : ℝ, (2 : ℝ) ^ (-(m.η * j)) = μ := ⟨-(Real.logb 2 μ / m.η), by
    rw [mul_neg, neg_neg, mul_div_cancel₀ _ hη.ne', Real.rpow_logb two_pos (by norm_num) μ0]⟩
  have hk := help_lowered H j k1
  have sm : ∀ r a b, W r ((k₀ a b).lowered j) ≤ μ := fun r a b => by
    rw [lowered_low H j (k1 a b), hj]
    exact mul_le_of_le_one_right μ0.le (k2 r a b)
  have hC : ∀ r, C r (.node s (.edge s a 0) (fun a b => (k₀ a b).lowered j) once) =
      C r (.node s (.edge s a 0) k₀ once) := fun r => by
    rw [H.nodeC, H.nodeC, hk r s]
  have dp : (Tree.node s (.edge s a 0) (fun a b => (k₀ a b).lowered j) once).depth = 0 + 1 :=
    Tree.depth_node (Nat.zero_le _) fun a b => (Tree.lowered_depth j _).trans (k1 a b)
  refine ⟨_, dp, ?_, ?_⟩
  · obtain ⟨g0, g1⟩ := near_low H hω s s _ once (sm s)
    obtain ⟨p0, p1⟩ := help_mem H s s k₀
    rw [H.nodeW, hC, (once_stay W s _).1, hk s s, ← eV, ← est]
    have h2 : (1 - help m ε W s s k₀) * (share ε false * st) ≤ st := by
      have h3 : share ε false * st ≤ st := mul_le_of_le_one_left st0.le (share_le _ _)
      exact (mul_le_of_le_one_left (mul_pos (share_pos _ _) st0).le (by linarith)).trans h3
    have h4 := mul_le_mul_of_nonneg_left h2 V0.le
    have h5 := g1.trans (eμ ▸ min_le_left _ _)
    linarith
  · obtain ⟨g0, g1⟩ := near_low H hω (!s) s _ once (sm (!s))
    obtain ⟨g0', -⟩ := near_low H hω s s _ once (sm s)
    rw [H.nodeW, H.nodeW, hC, hC, (once_stay W s _).1, (once_stay W s _).2, hk, hk, ← eV, ← eV',
      ← est, ← eX]
    have h5 := (le_div_iff₀ K0).1 (g1.trans (eμ ▸ min_le_right _ _))
    have h6 : K₂ * X ≤ V * ((1 - help m ε W s s k₀) * (share ε false * st)) := by
      have p2 : 0 ≤ 1 - help m ε W (!s) s k₀ := (sub_pos.2 hl).le
      have p3 := two_pow_pos (m.η * (ε₀ + ε - d / 4))
      have p4 := two_pow_pos (shiftOf m ε ε₀ - m.η * d / 4)
      have h7 : (2 : ℝ) ^ (m.η * (ε₀ + ε - d / 4)) * V' ≤ V := by
        have h8 := mul_le_mul_of_nonneg_left hV p3.le
        rwa [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at h8
      calc K₂ * X = (2 ^ (m.η * (ε₀ + ε - d / 4)) * V') *
            ((2 ^ (shiftOf m ε ε₀ - m.η * d / 4) * (1 - help m ε W (!s) s k₀)) *
              (share ε false * st)) := by
            rw [eK, eX, share_false]
            ring
        _ ≤ _ := mul_le_mul h7 (mul_le_mul_of_nonneg_right k4
            (mul_pos (share_pos _ _) st0).le) (mul_nonneg (mul_nonneg p4.le p2)
              (mul_pos (share_pos _ _) st0).le) V0.le
    rw [mul_add]
    linarith

/-- **After every number of moves the levels and the powers can be apart by almost the bounds of
`near_both`.**

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `C`, `W`: the count and the long-term count of each tree, in each of the two hierarchies
* `H`: these are counts of the example (`Reads`)
* `hζ`: the exponent for sure chances is positive
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `hp₀`: the volume with which the metric compares is positive
* `hω`: the robot discounts
* `hε`: the error of the chances is not negative
* `h0`: the error of the values is not negative
* `n`: the number of moves left

The result: both statements, for all numbers below the bounds. -/
theorem apart (H : Reads m ε ε₀ C W) (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) : ∀ n,
      (∀ e < ruleL m ε ε₀ n, LowApart m W n e) ∧ ∀ f < ruleP m ε ε₀ n, PowApart m C n f
  | 0 => ⟨fun _ he => edge_apart H hη he.le, fun _ hf => edge_power H hζ hf.le⟩
  | n + 1 => by
    obtain ⟨hL, hP⟩ := apart H hζ hη hβ hp₀ hω hε h0 n
    refine ⟨fun e he => ?_, fun f hf => pow_step H hζ hη hβ hp₀ hL hP (by rwa [ruleP_succ] at hf)⟩
    rw [ruleL_succ, ← sub_lt_iff_lt_add, lt_max_iff] at he
    have late : e < ruleL m ε ε₀ n + shiftOf m ε (ruleL m ε ε₀ n) / m.η + ε / m.η →
        LowApart m W (n + 1) e := low_late H hζ hη hβ hp₀ hω h0 hL
    rcases he with he | he
    · rcases le_total 1 m.η with h | h
      · rw [max_eq_left ((div_le_one hη).2 h), mul_one] at he
        exact low_step H hζ hη hβ hp₀ hω hL hP (by linarith)
      · rw [max_eq_right ((one_le_div hη).2 h), mul_one_div] at he
        cases n with
        | zero =>
          have h1 : ruleP m ε ε₀ 0 = ε₀ := rfl
          have h2 : ruleL m ε ε₀ 0 = ε₀ := rfl
          rw [h1, h2] at he
          exact low_first H hζ hη hβ hp₀ hω h0 (by linarith)
        | succ n =>
          refine late ?_
          have h1 : ε ≤ ε / m.η := (le_div_iff₀ hη).2 (mul_le_of_le_one_right hε h)
          have h2 := le_max_left (ruleP m ε ε₀ n + ε + shiftOf m ε (ruleL m ε ε₀ n) *
            max 1 (1 / m.η)) (ruleL m ε ε₀ n + shiftOf m ε (ruleL m ε ε₀ n) / m.η)
          have h3 := mul_le_mul_of_nonneg_left (le_max_left 1 (1 / m.η))
            (shift_nonneg hβ.le hη hε h0 n)
          rw [mul_one] at h3
          rw [ruleP_succ m ε ε₀ n] at he
          have h4 := ruleL_succ m ε ε₀ n
          linarith
    · exact late (by linarith)

/-- **One pair of hierarchies comes as close to both bounds as one likes, for every number of
moves.** The robot follows the soft rule in both.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `hζ`: the exponent for sure chances is positive
* `hξ`: the exponent that compares the persons is positive
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `hp₀`: the volume with which the metric compares is positive
* `hω`: the robot discounts
* `hε`: the error of the chances is not negative
* `h0`: the error of the values is not negative

The result: two hierarchies that differ as `near_both` allows, and the behaviour of the robot in
them. For each `n` and each number below a bound there is a situation with `n` moves left in which
the difference is greater than this number. -/
theorem both_grow (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    ∃ N N' : OpenHier Unit Unit Bool Unit TreeSt, N.par = m ∧ Near N N' ε ε₀ ∧ N.Ok ∧ N'.Ok ∧
      N.Sound ∧ N'.Sound ∧ (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) ∧
        ∃ p p', N.Consistent p ∧ N'.Consistent p' ∧ ∀ n,
          (∀ B < ruleL m ε ε₀ n, ∃ s, N.base.rank s = n ∧ B < |N.L p s - N'.L p' s|) ∧
            ∀ B < ruleP m ε ε₀ n, ∃ s, N.base.rank s = n ∧ B < |N.P p s - N'.P p' s| := by
  have h1 : ∀ r, ∃ p, (grove m ε ε₀ r).Consistent p := fun r =>
    (consistent_exactly_one (N := grove m ε ε₀ r) grove_ok).imp fun _ h => h.1
  choose p hp using h1
  have H := grove_reads (ε := ε) hζ hξ hp₀ hω h0 hp
  refine ⟨grove m ε ε₀ true, grove m ε ε₀ false, rfl, grove_near hζ.le hη.le hω hε h0 _ _,
    grove_ok, grove_ok, grove_sound hζ hp₀ hω h0, grove_sound hζ hp₀ hω h0,
      grove_edge hη.le h0 _ _, p true, p false, hp _, hp _, fun n =>
        ⟨fun B hB => ?_, fun B hB => ?_⟩⟩
  · obtain ⟨e, h2, h3⟩ := exists_between hB
    obtain ⟨t, t1, -, t2⟩ := (apart H hζ hη hβ hp₀ hω hε h0 n).1 e h3 true 1 zero_lt_one
    refine ⟨spot t, (grove_rank t).trans t1, h2.trans_le ?_⟩
    have a1 := H.pos true t
    have h4 := Real.logb_le_logb_of_le one_lt_two (mul_pos (two_pow_pos _) a1) t2
    rw [Real.logb_mul (two_pow_pos _).ne' a1.ne', Real.logb_rpow two_pos (by norm_num)] at h4
    refine le_trans ?_ (le_abs_self _)
    show e ≤ levelL m.η ((grove m ε ε₀ true).VL (p true) (spot t)) -
      levelL m.η ((grove m ε ε₀ false).VL (p false) (spot t))
    unfold levelL
    rw [show ∀ x y : ℝ, -(1 / m.η) * x - -(1 / m.η) * y = (y - x) / m.η from fun x y => by ring,
      le_div_iff₀ hη]
    have h5 : Real.logb 2 ((grove m ε ε₀ !true).VL (p !true) (spot t)) =
      Real.logb 2 ((grove m ε ε₀ false).VL (p false) (spot t)) := rfl
    linarith
  · obtain ⟨e, h2, h3⟩ := exists_between hB
    obtain ⟨M₀, hM⟩ := (apart H hζ hη hβ hp₀ hω hε h0 n).2 e h3 true
    obtain ⟨t, t1, t3, t2⟩ := hM _ (le_max_left M₀ 1)
    rw [← t3] at t2
    refine ⟨spot t, (grove_rank t).trans t1, h2.trans_le ?_⟩
    have a1 : 0 < (grove m ε ε₀ true).V (p true) () (spot t) :=
      zero_lt_one.trans_le (H.one_le true t)
    have h4 := Real.logb_le_logb_of_le one_lt_two (mul_pos (two_pow_pos _) a1) t2
    rw [Real.logb_mul (two_pow_pos _).ne' a1.ne', Real.logb_rpow two_pos (by norm_num)] at h4
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    rw [grove_P hξ.ne', grove_P hξ.ne', levelI, levelI, ← mul_sub, one_div_mul_eq_div,
      le_div_iff₀ hζ]
    have h5 : Real.logb 2 ((grove m ε ε₀ !true).V (p !true) () (spot t)) =
      Real.logb 2 ((grove m ε ε₀ false).V (p false) () (spot t)) := rfl
    linarith

/-- Numbers `E n` and `F n` bound the errors: for all pairs of hierarchies that differ as
`near_both` allows, with one person, one model whose situations are finite trees, and a robot with
two actions that follows the soft rule in both, the long-term levels differ by at most `E n` bits
and the powers by at most `F n` bits if `n` moves are left.

* `m`: the numbers of the metric
* `ε`: the error of the chances, in bits
* `ε₀`: the error of the values at the end, in bits
* `E`: the bound for the long-term level, for each number of moves
* `F`: the bound for the power, for each number of moves

The result: these are valid bounds. -/
def BothBounds (m : MetricPar) (ε ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  ∀ N N' : OpenHier Unit Unit Bool Unit TreeSt, N.par = m → Near N N' ε ε₀ → N.Ok →
    N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
      ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
        |N.L p s - N'.L p' s| ≤ E (N.base.rank s) ∧ |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- **The bounds of `near_both` are the least ones.**

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `hζ`: the exponent for sure chances is positive
* `hξ`: the exponent that compares the persons is positive
* `hη`: the exponent of the long-term level is positive
* `hβ`: the robot reacts to the ratings
* `hp₀`: the volume with which the metric compares is positive
* `hω`: the robot discounts
* `hε`: the error of the chances is not negative
* `h0`: the error of the values is not negative
* `E`: the bound for the long-term level, for each number of moves (implicit)
* `F`: the bound for the power, for each number of moves (implicit)

The result: `E` and `F` are valid bounds if and only if they are nowhere below `ruleL m ε ε₀` and
`ruleP m ε ε₀`. -/
theorem bothBounds_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {E F : ℕ → ℝ} :
    BothBounds m ε ε₀ E F ↔ ∀ n, ruleL m ε ε₀ n ≤ E n ∧ ruleP m ε ε₀ n ≤ F n := by
  refine ⟨fun hE n => ?_, fun hE N N' h1 h2 h3 h4 h5 h6 h7 p p' h8 h9 s => ?_⟩
  · obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, p, p', k8, k9, k10⟩ :=
      both_grow hζ hξ hη hβ hp₀ hω hε h0
    have key := hE N N' k1 k2 k3 k4 k5 k6 k7 p p' k8 k9
    refine ⟨le_of_forall_lt fun B hB => ?_, le_of_forall_lt fun B hB => ?_⟩
    · obtain ⟨s, hs, hs'⟩ := (k10 n).1 B hB
      exact hs'.trans_le (hs ▸ (key s).1)
    · obtain ⟨s, hs, hs'⟩ := (k10 n).2 B hB
      exact hs'.trans_le (hs ▸ (key s).2)
  · subst h1
    obtain ⟨-, h10, h11, -⟩ := near_both h2 h7 h3 h4 h5 h6 hξ hη hβ.le hε h0 h8 h9 s
    exact ⟨h11.trans (hE _).1, h10.trans (hE _).2⟩

end SafeAgents.Rough
