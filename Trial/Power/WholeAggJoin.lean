import Trial.Power.WholeLowCore

/-!
# Trial: joining two groups of players, the real-number core of the aggregate power

A device for `WholeAggCore.lean`. When the axioms on an aggregate power hold, two groups of players
enter only through their two values, so there is an operation `x ⊕ y`, the value of a pair of
groups with the values `x` and `y`, and there is the value `W(ω)` of one player of weight `ω` with
the power 0. Their laws are collected in `JoinLaws`.

The result, `JoinLaws.eq_log`: `W(ω) = W(2) log₂ ω` for all real weights `ω > 0`, and `W(2) ≠ 0`.

No continuity is assumed. The steps:

1. `W(n ω) = W(n) + W(ω)` for whole numbers `n ≥ 1` (`mul_nat`).
2. `W(2) ≠ 0` (`two_ne_zero`): otherwise every group could be doubled without any effect, and then
   `0 ⊕ 1` would be both 0 and 1.
3. If `W(2) < 0`, joining any group lowers the value (`join_lt`), so `W` is strictly decreasing.
4. A decreasing function with the law of step 1 is `W(2) log₂` on whole numbers (`eq_log_nat`), so
   on fractions, so everywhere.
5. The case `W(2) > 0` is the same after a change of all signs (`neg`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeAgg

/-- **The laws of joining**: a device for the proof of the characterisation of the aggregate power.

* `op`: the value `op x y` of a pair of groups with the values `x` and `y`
* `W`: the value of one player with the power 0, as a function of its weight

The result is a proposition, the conjunction of the fields. -/
structure JoinLaws (op : ℝ → ℝ → ℝ) (W : ℝ → ℝ) : Prop where
  /-- the order of the two groups plays no role -/
  comm : ∀ x y, op x y = op y x
  /-- the order in which three groups are joined plays no role -/
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  /-- joining the same group does not change a comparison -/
  le_iff : ∀ x x' y, op x y ≤ op x' y ↔ x ≤ x'
  /-- a common shift of the two values shifts the result -/
  shift : ∀ x y t, op (x + t) (y + t) = op x y + t
  /-- a player of weight 1 with the power 0 has the value 0 -/
  one : W 1 = 0
  /-- a player can be split into two with the same power -/
  add : ∀ ω ω', 0 < ω → 0 < ω' → W (ω + ω') = op (W ω) (W ω')

namespace JoinLaws

variable {op : ℝ → ℝ → ℝ} {W : ℝ → ℝ}

/-- the change of all signs keeps the laws.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws

The result is the laws of `−op(−x, −y)` and `−W`. -/
theorem neg (h : JoinLaws op W) : JoinLaws (fun x y => -op (-x) (-y)) fun ω => -W ω where
  comm x y := by rw [h.comm]
  assoc x y z := by simp only [neg_neg, h.assoc]
  le_iff x x' y := by rw [neg_le_neg_iff, h.le_iff, neg_le_neg_iff]
  shift x y t := by rw [neg_add, neg_add, h.shift, neg_add, neg_neg]
  one := by rw [h.one, neg_zero]
  add ω ω' hω hω' := by simp only [neg_neg, h.add ω ω' hω hω']

/-- a comparison in the second place.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `x`: the common group
* `y`, `y'`: the two values

The result is `op x y ≤ op x y' ↔ y ≤ y'`. -/
theorem le_iff_right (h : JoinLaws op W) (x y y' : ℝ) : op x y ≤ op x y' ↔ y ≤ y' := by
  rw [h.comm x y, h.comm x y', h.le_iff]

/-- the value of `n + 1` players of weight `ω`: that of `n + 1` players of weight 1, shifted.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `ω`: the weight (implicit)
* `hω`: it is positive
* `n`: the number minus 1

The result is `W ((n + 1) * ω) = W (n + 1) + W ω`. -/
theorem mul_nat (h : JoinLaws op W) {ω : ℝ} (hω : 0 < ω) (n : ℕ) :
    W ((n + 1 : ℝ) * ω) = W (n + 1 : ℝ) + W ω := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_add, one_mul, h.one, zero_add]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [Nat.cast_succ, show ((n : ℝ) + 1 + 1) * ω = (n + 1) * ω + ω by ring,
      h.add _ _ (mul_pos hn hω) hω, ih, h.add _ _ hn one_pos, h.one, ← h.shift, zero_add]

/-- the value of a whole number that is not 0, times a weight.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `ω`: the weight (implicit)
* `hω`: it is positive
* `n`: the number (implicit)
* `hn`: it is not 0

The result is `W (n * ω) = W n + W ω`. -/
theorem mul_nat' (h : JoinLaws op W) {ω : ℝ} (hω : 0 < ω) {n : ℕ} (hn : n ≠ 0) :
    W ((n : ℝ) * ω) = W (n : ℝ) + W ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.cast_succ]
  exact h.mul_nat hω k

/-- the value of a power of a whole number.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `n`: the number (implicit)
* `hn`: it is not 0
* `k`: the exponent

The result is `W (n ^ k) = k * W n`. -/
theorem pow_nat (h : JoinLaws op W) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    W ((n : ℝ) ^ k) = k * W (n : ℝ) := by
  induction k with
  | zero => rw [pow_zero, h.one, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [pow_succ', h.mul_nat' (pow_pos hn' k) hn, ih, Nat.cast_succ]
    ring

/-- **Doubling a group has an effect**: `W 2 ≠ 0`.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws

The result is that inequality. -/
theorem two_ne_zero (h : JoinLaws op W) : W 2 ≠ 0 := by
  intro h2
  have h0 : op 0 0 = 0 := by
    have e := h.add 1 1 one_pos one_pos
    rw [h.one, one_add_one_eq_two, h2] at e
    exact e.symm
  have hx : ∀ x, op x x = x := fun x => by
    have e := h.shift 0 0 x
    rwa [h0, zero_add] at e
  -- both arguments of `op 0 1` are absorbed
  have e1 : op 0 1 = 0 := by
    refine le_antisymm ((h.le_iff _ _ 1).1 ?_) ((h.le_iff _ _ 1).1 ?_) <;>
      rw [h.assoc, hx]
  have e2 : op 0 1 = 1 := by
    refine le_antisymm ((h.le_iff_right 0 _ _).1 ?_) ((h.le_iff_right 0 _ _).1 ?_) <;>
      rw [← h.assoc, hx]
  exact zero_ne_one (e1.symm.trans e2)

/-- **If doubling lowers the value, joining any group does.**

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `h2`: `W 2 < 0`
* `x`, `y`: the two values

The result is `op x y < x`. -/
theorem join_lt (h : JoinLaws op W) (h2 : W 2 < 0) (x y : ℝ) : op x y < x := by
  by_contra hcon
  have hle : x ≤ op x y := not_lt.1 hcon
  -- then joining any number of copies of `y` does not lower the value either
  have key : ∀ n : ℕ, x ≤ op x (W (n + 1 : ℝ) + y) := by
    intro n
    induction n with
    | zero => rwa [Nat.cast_zero, zero_add, h.one, zero_add]
    | succ n ih =>
      have e : W ((n : ℝ) + 1 + 1) + y = op (W (n + 1 : ℝ) + y) y := by
        rw [h.add _ _ (by positivity) one_pos, h.one, ← h.shift, zero_add]
      rw [Nat.cast_succ, e, ← h.assoc]
      exact hle.trans ((h.le_iff _ _ y).2 ih)
  -- but the value of many copies falls without bound
  obtain ⟨k, hk⟩ := exists_nat_ge ((y - x) / -W 2)
  have hk' : W ((2 : ℕ) ^ k : ℝ) + y ≤ x := by
    rw [h.pow_nat (by norm_num) k]
    have := (div_le_iff₀ (neg_pos.2 h2)).1 hk
    push_cast
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℕ) ^ k = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k (by norm_num))
  have hn' : ((2 : ℕ) : ℝ) ^ k = n + 1 := by exact_mod_cast hn
  rw [hn'] at hk'
  have e1 := (key n).trans ((h.le_iff_right x _ _).2 hk')
  have e2 : op x x = W 2 + x := by
    have e := h.shift 0 0 x
    rw [zero_add] at e
    rw [e, ← one_add_one_eq_two, h.add 1 1 one_pos one_pos, h.one]
  linarith

/-- if doubling lowers the value, more weight does.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `h2`: `W 2 < 0`
* `ω`, `ω'`: two weights (implicit)
* `hω`: the first is positive
* `hlt`: the second is larger

The result is `W ω' < W ω`. -/
theorem anti (h : JoinLaws op W) (h2 : W 2 < 0) {ω ω' : ℝ} (hω : 0 < ω) (hlt : ω < ω') :
    W ω' < W ω := by
  have e := h.add ω (ω' - ω) hω (sub_pos.2 hlt)
  rw [add_sub_cancel] at e
  rw [e]
  exact h.join_lt h2 _ _

/-- the weights in weak order.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `h2`: `W 2 < 0`
* `ω`, `ω'`: two weights (implicit)
* `hω`: the first is positive
* `hle`: the second is at least as large

The result is `W ω' ≤ W ω`. -/
theorem anti_le (h : JoinLaws op W) (h2 : W 2 < 0) {ω ω' : ℝ} (hω : 0 < ω) (hle : ω ≤ ω') :
    W ω' ≤ W ω := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (h.anti h2 hω hlt).le

/-- **On whole numbers the value is a logarithm**: a decreasing function that turns products into
sums.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `h2`: `W 2 < 0`
* `n`: the number (implicit)
* `hn`: it is not 0

The result is `W n = W 2 * log₂ n`. -/
theorem eq_log_nat (h : JoinLaws op W) (h2 : W 2 < 0) {n : ℕ} (hn : n ≠ 0) :
    W (n : ℝ) = W 2 * Real.logb 2 n := by
  -- the difference of the two sides is bounded by `−W 2` at every whole number
  have hb : ∀ N : ℕ, N ≠ 0 → |W (N : ℝ) - W 2 * Real.logb 2 N| ≤ -W 2 := fun N hN => by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have hl : ((2 : ℕ) : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN
    have hu : (N : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (Nat.log 2 N + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
    have hpos : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ Nat.log 2 N := by positivity
    have w1 := h.anti_le h2 hpos hl
    have w2 := h.anti_le h2 hN' hu
    rw [h.pow_nat (by norm_num)] at w1 w2
    have l1 : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hN', Real.rpow_natCast]
      exact_mod_cast hl
    have l2 : Real.logb 2 N ≤ (Nat.log 2 N : ℝ) + 1 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two hN', ← Nat.cast_succ, Real.rpow_natCast]
      exact_mod_cast hu
    have m1 := mul_le_mul_of_nonpos_left l1 h2.le
    have m2 := mul_le_mul_of_nonpos_left l2 h2.le
    push_cast at w1 w2
    rw [abs_le]
    constructor <;> nlinarith
  -- and it is `k` times as large at the power `n ^ k`
  by_contra hne
  have hd : 0 < |W (n : ℝ) - W 2 * Real.logb 2 n| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (-W 2 / |W (n : ℝ) - W 2 * Real.logb 2 n|)
  have e := hb (n ^ k) (pow_ne_zero k hn)
  rw [Nat.cast_pow, h.pow_nat hn, Real.logb_pow,
    show (k : ℝ) * W n - W 2 * (k * Real.logb 2 n) = k * (W n - W 2 * Real.logb 2 n) by ring,
    abs_mul, Nat.abs_cast] at e
  exact absurd ((div_lt_iff₀ hd).1 hk) (not_lt.2 e)

/-- the value is a logarithm on positive fractions.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `h2`: `W 2 < 0`
* `q`: the fraction (implicit)
* `hq`: it is positive

The result is `W q = W 2 * log₂ q`. -/
theorem eq_log_rat (h : JoinLaws op W) (h2 : W 2 < 0) {q : ℚ} (hq : 0 < q) :
    W (q : ℝ) = W 2 * Real.logb 2 q := by
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = q.num :=
    ⟨q.num.toNat, Int.toNat_of_nonneg (Rat.num_pos.2 hq).le⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (Rat.num_pos.2 hq).ne hm
  have e : (q.den : ℝ) * q = m := by
    have e1 : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
    have e2 : ((q.den : ℚ) * q : ℚ) = (m : ℚ) := by rw [e1, ← hm, Int.cast_natCast]
    exact_mod_cast e2
  have e1 := h.mul_nat' hq' q.den_ne_zero
  rw [e, h.eq_log_nat h2 hm0, h.eq_log_nat h2 q.den_ne_zero, ← e, Real.logb_mul hd hq'.ne'] at e1
  linarith

/-- the value is a logarithm, if doubling lowers it.

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `h2`: `W 2 < 0`
* `ω`: the weight (implicit)
* `hω`: it is positive

The result is `W ω = W 2 * log₂ ω`. -/
theorem eq_log_of_neg (h : JoinLaws op W) (h2 : W 2 < 0) {ω : ℝ} (hω : 0 < ω) :
    W ω = W 2 * Real.logb 2 ω := by
  -- the weight at which the logarithm has the value `W ω`
  have ht : 0 < (2 : ℝ) ^ (W ω / W 2) := Real.rpow_pos_of_pos two_pos _
  have hlt : W 2 * Real.logb 2 ((2 : ℝ) ^ (W ω / W 2)) = W ω := by
    rw [Real.logb_rpow two_pos (by norm_num), mul_div_cancel₀ _ h2.ne]
  have hmono : ∀ {s t : ℝ}, 0 < s → s < t → W 2 * Real.logb 2 t < W 2 * Real.logb 2 s :=
    fun hs hst => mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two hs hst) h2
  rcases lt_trichotomy ((2 : ℝ) ^ (W ω / W 2)) ω with hcon | he | hcon
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcon
    have hq : (0 : ℝ) < q := ht.trans hq1
    have e1 := h.anti h2 hq hq2
    have e2 := hmono ht hq1
    rw [hlt, ← h.eq_log_rat h2 (Rat.cast_pos.1 hq)] at e2
    exact absurd e1 (lt_asymm e2)
  · rw [← hlt, he]
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcon
    have hq : (0 : ℝ) < q := hω.trans hq1
    have e1 := h.anti h2 hω hq1
    have e2 := hmono hq hq2
    rw [hlt, ← h.eq_log_rat h2 (Rat.cast_pos.1 hq)] at e2
    exact absurd e1 (lt_asymm e2)

/-- **The value of a weight is a logarithm**: under the laws of joining, `W(ω) = W(2) log₂ ω` for
every real weight `ω > 0`. (`W 2` is not 0: `two_ne_zero`.)

* `op`, `W`: the join and the value of a weight (implicit)
* `h`: the laws
* `ω`: the weight (implicit)
* `hω`: it is positive

The result is that equation. -/
theorem eq_log (h : JoinLaws op W) {ω : ℝ} (hω : 0 < ω) : W ω = W 2 * Real.logb 2 ω := by
  rcases lt_or_gt_of_ne h.two_ne_zero with h2 | h2
  · exact h.eq_log_of_neg h2 hω
  · have e := h.neg.eq_log_of_neg (neg_neg_of_pos h2) hω
    linarith

end JoinLaws

end WholeAgg

end SafeAgents
