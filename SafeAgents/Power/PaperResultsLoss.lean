import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Monoid.Multiset

/-!
# The loss of one human against the gains of others: the arithmetic

Plan task 3.7 (a), Corollary 1 of the EMPO paper for any initial level (ruling 72;
`notes/phase-b-paper-results.md`).  On the forms of the level P the aggregate of the individual
powers `x_h` is, for a given number of humans, a strictly decreasing function of

  `lossSum ξ m = ∑_{x ∈ m} 2^(−ξ x)`.

One human falls from the level `x` to a lower level `x₀`, and others rise from the levels `zs` to
any higher levels `ys`; the remaining humans `rest` keep theirs.

* `lossSum_lt_of_le`: if `∑_{z ∈ zs} 2^(−ξ z) ≤ 2^(−ξ x₀) − 2^(−ξ x)`, the sum rises, whatever the
  levels `ys`: the loss is not made up.
* `exists_lossSum_lt`: otherwise the sum falls once the levels `ys` are high enough: the loss is
  more than made up.
* `lossSum_replicate_le_iff`: for `k` others who all start at the level `x` of the first human, the
  condition is `k ≤ 2^(ξ (x − x₀)) − 1`.

The statements about the objects of the levels I and P are in `Trial/Power/PaperResultsCor1.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The sum of losses of a profile of individual powers**: `∑_{x ∈ m} 2^(−ξ x)`, the quantity
that the log-sum and the log-mean form of present aggregate power are strictly decreasing in.

* `ξ`: the parameter of inequality aversion
* `m`: the profile, the multiset of the individual powers

The result is that real number. -/
noncomputable def lossSum (ξ : ℝ) (m : Multiset ℝ) : ℝ :=
  (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum

/-- the sum of losses with one more human.

* `ξ`: the parameter of inequality aversion
* `x`: the level of the further human
* `m`: the profile of the others

The result is `lossSum ξ (x ::ₘ m) = 2^(−ξ x) + lossSum ξ m`. -/
theorem lossSum_cons (ξ x : ℝ) (m : Multiset ℝ) :
    lossSum ξ (x ::ₘ m) = 2 ^ (-(ξ * x)) + lossSum ξ m := by
  simp [lossSum]

/-- the sum of losses of two groups together.

* `ξ`: the parameter of inequality aversion
* `m`, `m'`: the profiles of the two groups

The result is `lossSum ξ (m + m') = lossSum ξ m + lossSum ξ m'`. -/
theorem lossSum_add (ξ : ℝ) (m m' : Multiset ℝ) :
    lossSum ξ (m + m') = lossSum ξ m + lossSum ξ m' := by
  simp [lossSum]

/-- the sum of losses of `k` humans at one level.

* `ξ`: the parameter of inequality aversion
* `k`: the number of humans
* `x`: their level

The result is `lossSum ξ (replicate k x) = k 2^(−ξ x)`. -/
theorem lossSum_replicate (ξ : ℝ) (k : ℕ) (x : ℝ) :
    lossSum ξ (Multiset.replicate k x) = k * 2 ^ (-(ξ * x)) := by
  simp [lossSum]

/-- the sum of losses is not negative.

* `ξ`: the parameter of inequality aversion
* `m`: the profile

The result is `0 ≤ lossSum ξ m`. -/
theorem lossSum_nonneg (ξ : ℝ) (m : Multiset ℝ) : 0 ≤ lossSum ξ m := by
  refine Multiset.sum_nonneg fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
  positivity

/-- the sum of losses of at least one human is positive.

* `ξ`: the parameter of inequality aversion
* `m`: the profile (implicit)
* `hm`: `m` is not empty

The result is `0 < lossSum ξ m`. -/
theorem lossSum_pos (ξ : ℝ) {m : Multiset ℝ} (hm : m ≠ 0) : 0 < lossSum ξ m := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [lossSum_cons]
  exact add_pos_of_pos_of_nonneg (by positivity) (lossSum_nonneg ξ t)

/-- **The loss is not made up** if the losses of the others at their old levels are at most the
rise of the first human's: the sum of losses rises, whatever the others' new levels.

* `ξ`, `x`, `x₀`: the parameter, the first human's old and new level (implicit)
* `hξ`: `0 < ξ`
* `hx`: `x₀ < x`
* `zs`, `ys`: the old and the new levels of the others (implicit)
* `rest`: the levels of the remaining humans, which do not change
* `hc`: `zs` and `ys` have the same number of members
* `h`: `∑_{z ∈ zs} 2^(−ξ z) ≤ 2^(−ξ x₀) − 2^(−ξ x)`

The result is that the sum of losses of `x, zs, rest` is less than that of `x₀, ys, rest`. -/
theorem lossSum_lt_of_le {ξ x x₀ : ℝ} (hξ : 0 < ξ) (hx : x₀ < x) {zs ys : Multiset ℝ}
    (rest : Multiset ℝ) (hc : Multiset.card zs = Multiset.card ys)
    (h : lossSum ξ zs ≤ 2 ^ (-(ξ * x₀)) - 2 ^ (-(ξ * x))) :
    lossSum ξ (x ::ₘ (zs + rest)) < lossSum ξ (x₀ ::ₘ (ys + rest)) := by
  rw [lossSum_cons, lossSum_add, lossSum_cons, lossSum_add]
  rcases eq_or_ne ys 0 with hy | hy
  · have hz : zs = 0 := Multiset.card_eq_zero.1 (by rw [hc, hy, Multiset.card_zero])
    have h1 : (2 : ℝ) ^ (-(ξ * x)) < 2 ^ (-(ξ * x₀)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (neg_lt_neg (mul_lt_mul_of_pos_left hx hξ))
    rw [hz, hy]
    linarith
  · have h1 := lossSum_pos ξ hy
    linarith

/-- **Otherwise the loss is more than made up**: raising the others to one common level that is
high enough lowers the sum of losses.

* `ξ`, `x`, `x₀`: the parameter, the first human's old and new level (implicit)
* `hξ`: `0 < ξ`
* `zs`: the old levels of the others (implicit)
* `h`: `2^(−ξ x₀) − 2^(−ξ x) < ∑_{z ∈ zs} 2^(−ξ z)`

The result is a level `y`, at least 0 and at least every level of `zs`, such that for every
`rest` the sum of losses of `x₀`, the others at `y`, and `rest` is less than that of `x`, `zs`
and `rest`. -/
theorem exists_lossSum_lt {ξ x x₀ : ℝ} (hξ : 0 < ξ) {zs : Multiset ℝ}
    (h : (2 : ℝ) ^ (-(ξ * x₀)) - 2 ^ (-(ξ * x)) < lossSum ξ zs) :
    ∃ y : ℝ, 0 ≤ y ∧ (∀ z ∈ zs, z ≤ y) ∧ ∀ rest : Multiset ℝ,
      lossSum ξ (x₀ ::ₘ (Multiset.replicate (Multiset.card zs) y + rest)) <
        lossSum ξ (x ::ₘ (zs + rest)) := by
  classical
  have h1 : Filter.Tendsto (fun y : ℝ => (Multiset.card zs : ℝ) * 2 ^ (-(ξ * y)))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun y : ℝ => -(ξ * y)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hξ)
    have h3 := ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp h2).const_mul
      (Multiset.card zs : ℝ)
    simpa using h3
  have h4 : ∀ᶠ y : ℝ in Filter.atTop, (Multiset.card zs : ℝ) * 2 ^ (-(ξ * y)) <
      lossSum ξ zs - (2 ^ (-(ξ * x₀)) - 2 ^ (-(ξ * x))) :=
    h1.eventually_lt_const (sub_pos.2 h)
  have h5 : ∀ᶠ y : ℝ in Filter.atTop, ∀ z ∈ zs.toFinset, z ≤ y :=
    (Filter.eventually_all_finset zs.toFinset).2 fun z _ => Filter.eventually_ge_atTop z
  obtain ⟨y, hy1, hy2, hy3⟩ := (h4.and (h5.and (Filter.eventually_ge_atTop 0))).exists
  refine ⟨y, hy3, fun z hz => hy2 z (Multiset.mem_toFinset.2 hz), fun rest => ?_⟩
  rw [lossSum_cons, lossSum_add, lossSum_cons, lossSum_add, lossSum_replicate]
  linarith

/-- **The bound on the number of the others** who start at the level of the first human.

* `ξ`, `x`, `x₀`: the parameter, the common old level, and the first human's new level
* `k`: the number of the others

The result is that the condition of `lossSum_lt_of_le` for `k` others at the level `x` is
`k ≤ 2^(ξ (x − x₀)) − 1`. -/
theorem lossSum_replicate_le_iff (ξ x x₀ : ℝ) (k : ℕ) :
    lossSum ξ (Multiset.replicate k x) ≤ 2 ^ (-(ξ * x₀)) - 2 ^ (-(ξ * x)) ↔
      (k : ℝ) ≤ 2 ^ (ξ * (x - x₀)) - 1 := by
  have h : (2 : ℝ) ^ (-(ξ * x₀)) = 2 ^ (ξ * (x - x₀)) * 2 ^ (-(ξ * x)) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  rw [lossSum_replicate, h, ← sub_one_mul]
  exact mul_le_mul_iff_left₀ (by positivity)

end SafeAgents
