import Trial.GoalFree.OnlyPossibleMixed

/-!
# Metrics for which only counts what is possible: the family does not contain all of them

`OnlyPossibleValues.lean` gives a family `betweenPossible r` with `r ≥ 1`, from the least to the
greatest metric of this kind. Here is a metric of this kind outside the family
(`onlyPossible_others`): `mixedPossible q`, from the weights that are at least a mean of weights
whose powers of order `q` add up to at least 1 on each set of outcomes that no plan is sure to
avoid.

The example is `threeWaysWith v`: three plans, each of which avoids one of three outcomes; the
volume of one outcome is `v`, that of the others 1. For equal volumes the new metric with `q = 3/2`
is above the least one, but for a small `v` it is below every member of the family with `r > 1`.

So the metrics of this kind are not ordered: there are two of them, neither of which is always at
least the other (`onlyPossible_incomparable`). Which metrics there are besides those of the two
families is open.

Definitions: `mixedPossible`, `threeWaysWith`.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {r q ρ s : ℝ}

/-! ### The second family -/

/-- **a second family of metrics for which only counts what is possible**, with a number `q ≥ 1`.

* `q`: the exponent of the weights, meant to be at least 1
* `β`: the order of the mean after a seen lot, meant to be below 0
* `s`: the rate of the delays
* `S`: the situation

The result is a number, in bits. -/
noncomputable def mixedPossible (q β s : ℝ) (S : Situation) : ℝ :=
  weightPower (MixedWeights BlockWeights q) (-β) s S

/-- **each member of the second family is such a metric.**

* `hq`, `hβ`, `hs`: `1 ≤ q`; `β < 0`; `0 ≤ s`
* `q`: the exponent (implicit), with `hq`: at least 1
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays (implicit), with `hs`: not negative

The result is the property. -/
theorem mixedPossible_metric (hq : 1 ≤ q) {β : ℝ} (hβ : β < 0) (hs : 0 ≤ s) :
    OnlyPossibleMetric β s (mixedPossible q β s) :=
  (blockWeights_rule.mixed hq).onlyPossibleMetric hβ hs

/-! ### Three plans, with a small volume of one outcome -/

/-- **three plans, each of which avoids one of three outcomes**, where one outcome has another
volume. Each plan leads to each of the other two outcomes with a chance of 1/2, and the outcomes
come at once.

* `v`: the volume of the third outcome, meant to be positive; the others have the volume 1

The result is the situation. -/
noncomputable def threeWaysWith (v : ℝ) : Situation :=
  ⟨Fin 3, ⟨Fin 3, fun i y => if (y : Fin 3) = i then 0 else 1 / 2⟩,
    fun y => if (y : Fin 3) = 2 then v else 1, fun _ => 0⟩

/-- it is a situation with its laws.

* `hv`: `0 < v`
* `v`: the volume of the third outcome (implicit), with `hv`: positive

The result is the three laws. -/
theorem ok_threeWaysWith {v : ℝ} (hv : 0 < v) : (threeWaysWith v).Ok :=
  ⟨ok_threeWays.menu, fun y => by
    have h : ∀ y : Fin 3, 0 < if y = 2 then v else 1 := fun y => by
      split_ifs
      exacts [hv, one_pos]
    exact h y, fun _ => le_rfl⟩

/-- the sum for weights on the three outcomes.

* `ρ`: minus the order of the mean after a seen lot
* `s`: the rate of the delays
* `v`: the volume of the third outcome
* `b`: the weights

The result is the equation. -/
theorem weightSum_threeWaysWith (ρ s v : ℝ) (b : Fin 3 → ℝ) :
    weightSum ρ s (threeWaysWith v) b
      = b 0 ^ (1 + ρ) + b 1 ^ (1 + ρ) + v * b 2 ^ (1 + ρ) := by
  have h : weightSum ρ s (threeWaysWith v) b
      = ∑ y : Fin 3, (if y = 2 then v else 1) * b y ^ (1 + ρ) :=
    Finset.sum_congr rfl fun (y : Fin 3) _ => by
      show (if y = 2 then v else 1) * 2 ^ (ρ * (s * 0)) * b y ^ (1 + ρ) = _
      rw [mul_zero, mul_zero, Real.rpow_zero, mul_one]
  rw [h, Fin.sum_univ_three]
  simp

/-! ### The first family on this example -/

/-- the cost of a plan that can lead to two outcomes, bounded by a sum that is linear in the costs.

* `hr`, `hv`, `h`: `1 ≤ r`; `0 ≤ v`; `v ≤ u`
* `r`: the exponent (implicit), with `hr`: at least 1
* `u`, `v`: the costs of the two outcomes (implicit), with `hv`: not negative, `h`: `v` is the
  smaller one

The result is the inequality. -/
theorem two_cost {u v : ℝ} (hr : 1 ≤ r) (hv : 0 ≤ v) (h : v ≤ u) :
    u ^ r + v ^ r ≤ (u + (2 ^ (1 / r) - 1) * v) ^ r := by
  have r0 : 0 < r := one_pos.trans_le hr
  have l := Real.Lp_add_le_of_nonneg (s := (Finset.univ : Finset (Fin 2))) (f := ![u - v, 0])
    (g := ![v, v]) hr (fun i _ => by fin_cases i <;> simp [h]) fun i _ => by
      fin_cases i <;> simp [hv]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel,
    zero_add] at l
  have e1 : ((u - v) ^ r + (0 : ℝ) ^ r) ^ (1 / r) = u - v := by
    rw [Real.zero_rpow r0.ne', add_zero, ← Real.rpow_mul (sub_nonneg.2 h),
      mul_one_div_cancel r0.ne', Real.rpow_one]
  have e2 : (v ^ r + v ^ r) ^ (1 / r) = 2 ^ (1 / r) * v := by
    rw [← two_mul, Real.mul_rpow zero_le_two (Real.rpow_nonneg hv _), ← Real.rpow_mul hv,
      mul_one_div_cancel r0.ne', Real.rpow_one]
  rw [e1, e2] at l
  have p : 0 ≤ u ^ r + v ^ r :=
    add_nonneg (Real.rpow_nonneg (hv.trans h) _) (Real.rpow_nonneg hv _)
  have l2 := Real.rpow_le_rpow (Real.rpow_nonneg p _) l r0.le
  rw [← Real.rpow_mul p, one_div_mul_cancel r0.ne', Real.rpow_one] at l2
  refine l2.trans (le_of_eq (congrArg (· ^ r) ?_))
  ring

/-- weights that are admissible for the first family on this example.

* `hr`, `h1`, `h2`: `1 ≤ r`; `1 / 2 ≤ c`; `2 ^ (1 / r) - 1 ≤ c`
* `r`: the exponent (implicit), with `hr`: at least 1
* `v`: the volume of the third outcome
* `c`: the weight on the third outcome (implicit), with `h1`, `h2`: large enough; the others have
  the weight 1/2

The result is the property. -/
theorem costWeights_threeWaysWith (hr : 1 ≤ r) (v : ℝ) {c : ℝ} (h1 : 1 / 2 ≤ c)
    (h2 : 2 ^ (1 / r) - 1 ≤ c) :
    CostWeights r (threeWaysWith v) fun y : Fin 3 => if y = 2 then c else 1 / 2 := by
  have r0 : 0 < r := one_pos.trans_le hr
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 ^ (1 / r) - 1 := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by
    rw [hk, sub_nonneg]
    exact Real.one_le_rpow one_le_two (one_div_pos.2 r0).le
  rw [← hk] at h2
  refine ⟨fun y => ?_, fun d hd => ?_⟩
  · have : ∀ y : Fin 3, 0 ≤ if y = 2 then c else 1 / 2 := fun y => by
      split_ifs <;> linarith
    exact this y
  change Fin 3 → ℝ at d
  have hd' : ∀ y : Fin 3, 0 ≤ d y := hd
  have e : ∑ y : Fin 3, (if y = 2 then c else 1 / 2) * d y
      = 1 / 2 * d 0 + 1 / 2 * d 1 + c * d 2 := by
    rw [Fin.sum_univ_three]
    simp
  have cost : ∀ i : Fin 3, planCost r (threeWaysWith v) d i
      = ∑ y : Fin 3, if y = i then 0 else d y ^ r := fun i =>
    Finset.sum_congr rfl fun (y : Fin 3) _ => by
      by_cases h : y = i
      · exact (ite_eq_left (ite_eq_left h)).trans (ite_eq_left h).symm
      · refine (ite_eq_right ?_).trans (ite_eq_right h).symm
        show ¬(if y = i then (0 : ℝ) else 1 / 2) = 0
        rw [ite_eq_right h]
        norm_num
  have two : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → ∀ x, (w ≤ u → u + k * w ≤ x) →
      (u ≤ w → w + k * u ≤ x) → u ^ r + w ^ r ≤ x ^ r := fun u w hu hw x h3 h4 => by
    rcases le_total w u with h | h
    · exact (two_cost hr hw h).trans (Real.rpow_le_rpow
        (hk ▸ add_nonneg hu (mul_nonneg k0 hw)) (hk ▸ h3 h) r0.le)
    · rw [add_comm]
      exact (two_cost hr hu h).trans (Real.rpow_le_rpow
        (hk ▸ add_nonneg hw (mul_nonneg k0 hu)) (hk ▸ h4 h) r0.le)
  have a0 := hd' 0
  have a1 := hd' 1
  have a2 := hd' 2
  show ∃ i, _ ≤ (∑ y : Fin 3, (if y = 2 then c else 1 / 2) * d y) ^ r
  rw [e]
  have cost0 : planCost r (threeWaysWith v) d (0 : Fin 3) = d 1 ^ r + d 2 ^ r := by
    rw [cost, Fin.sum_univ_three]
    simp
  have cost1 : planCost r (threeWaysWith v) d (1 : Fin 3) = d 0 ^ r + d 2 ^ r := by
    rw [cost, Fin.sum_univ_three]
    simp
  have cost2 : planCost r (threeWaysWith v) d (2 : Fin 3) = d 0 ^ r + d 1 ^ r := by
    rw [cost, Fin.sum_univ_three]
    simp
  rcases le_total (d 0) (d 1) with h01 | h01
  · rcases le_total (d 1) (d 2) with h12 | h12
    · exact ⟨(2 : Fin 3), cost2.trans_le (two _ _ a0 a1 _ (fun h => by nlinarith)
        fun h => by nlinarith)⟩
    · exact ⟨(1 : Fin 3), cost1.trans_le (two _ _ a0 a2 _ (fun h => by nlinarith)
        fun h => by nlinarith)⟩
  · rcases le_total (d 0) (d 2) with h02 | h02
    · exact ⟨(2 : Fin 3), cost2.trans_le (two _ _ a0 a1 _ (fun h => by nlinarith)
        fun h => by nlinarith)⟩
    · exact ⟨(0 : Fin 3), cost0.trans_le (two _ _ a1 a2 _ (fun h => by nlinarith)
        fun h => by nlinarith)⟩

/-! ### The second family on this example -/

/-- a bound for a number whose power of order `q` makes up for that of a small number.

* `hq`, `θ0`, `hθ`, `t0`, `t1`, `a0`: `1 ≤ q`; `0 ≤ θ`; `θ ^ q = 1 / 2`; `0 ≤ t`; `t ≤ 1`; `0 ≤ a`
* `h`: `1 ≤ a ^ q + (t * θ) ^ q`
* `q`: the exponent (implicit), with `hq`: at least 1
* `θ`: the number whose power of order `q` is 1/2 (implicit), with `θ0`, `hθ`
* `t`: the small number as a share of `θ` (implicit), with `t0`, `t1`: from 0 to 1
* `a`: the other number (implicit), with `a0`: not negative, `h`: the powers add up to at least 1

The result is the inequality. -/
theorem root_line {t θ a : ℝ} (hq : 1 ≤ q) (θ0 : 0 ≤ θ) (hθ : θ ^ q = 1 / 2) (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (a0 : 0 ≤ a) (h : 1 ≤ a ^ q + (t * θ) ^ q) :
    1 - t * (1 - θ) ≤ a := by
  have q0 : 0 < q := one_pos.trans_le hq
  by_contra hn
  have h1 := Real.rpow_lt_rpow a0 (not_le.1 hn) q0
  have h2 := (convexOn_rpow hq).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 θ0)
    (sub_nonneg.2 t1) t0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_one, Real.one_rpow, hθ] at h2
  have e : 1 - t + t * θ = 1 - t * (1 - θ) := by ring
  rw [e] at h2
  have h3 : t ^ q ≤ t := by
    have := Real.rpow_le_rpow_of_exponent_ge' t0 t1 zero_le_one hq
    rwa [Real.rpow_one] at this
  rw [Real.mul_rpow t0 θ0, hθ] at h
  linarith

/-- three numbers of which each two have powers that add up to at least 1: if the first two add up
to not much more than 1, then the third is not much less than 1.

* `hq`, `θ0`, `hθ`: `1 ≤ q`; `1 / 2 < θ`; `θ ^ q = 1 / 2`
* `a0`, `b0`, `c0`: `0 ≤ a`; `0 ≤ b`; `0 ≤ c`
* `hab`, `hac`, `hbc`: `1 ≤ a ^ q + b ^ q`; `1 ≤ a ^ q + c ^ q`; `1 ≤ b ^ q + c ^ q`
* `q`: the exponent (implicit), with `hq`: at least 1
* `θ`: the number whose power of order `q` is 1/2 (implicit), with `θ0`, `hθ`
* `a`, `b`, `c`: the three numbers (implicit), with `a0`, `b0`, `c0`: not negative, `hab`, `hac`,
  `hbc`: the powers of each two add up to at least 1

The result is the two inequalities. -/
theorem root_three {θ : ℝ} (hq : 1 ≤ q) (θ0 : 1 / 2 < θ) (hθ : θ ^ q = 1 / 2)
    {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hab : 1 ≤ a ^ q + b ^ q)
    (hac : 1 ≤ a ^ q + c ^ q) (hbc : 1 ≤ b ^ q + c ^ q) :
    1 ≤ a + b ∧ (2 * θ - 1) * (1 - c) ≤ a + b - 1 := by
  have p : 0 < θ := by linarith
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ a → 1 ≤ a ^ q + b ^ q → 1 ≤ b ^ q + c ^ q →
      1 ≤ a + b ∧ (2 * θ - 1) * (1 - c) ≤ a + b - 1 := by
    intro a b a0 b0 ba hab hbc
    rcases le_total b θ with h | h
    · have t0 : 0 ≤ b / θ := div_nonneg b0 p.le
      have t1 : b / θ ≤ 1 := (div_le_one p).2 h
      have e : b / θ * θ = b := div_mul_cancel₀ _ p.ne'
      have h1 := root_line hq p.le hθ t0 t1 a0 (by rwa [e])
      have h2 := root_line hq p.le hθ t0 t1 c0 (by rw [e]; linarith)
      have h3 : 0 ≤ b / θ * (2 * θ - 1) := mul_nonneg t0 (by linarith)
      have h4 : b / θ * (2 * θ - 1) ≤ a + b - 1 := by nlinarith
      refine ⟨by linarith, le_trans ?_ h4⟩
      have h5 : 1 - c ≤ b / θ * (1 - θ) := by linarith
      have h6 : b / θ * (1 - θ) ≤ b / θ := mul_le_of_le_one_right t0 (by linarith)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h5.trans h6) (by linarith)
    · have h1 : (2 * θ - 1) * (1 - c) ≤ 2 * θ - 1 :=
        mul_le_of_le_one_right (by linarith) (by linarith)
      exact ⟨by linarith, by linarith⟩
  rcases le_total b a with h | h
  · exact key a b a0 b0 h hab hbc
  · have := key b a b0 a0 h (by linarith) hac
    rwa [add_comm b a] at this

/-- the same for the weights of the second family on this example.

* `hq`, `θ0`, `hθ`: `1 ≤ q`; `1 / 2 < θ`; `θ ^ q = 1 / 2`
* `h`: `GoalFree.MixedWeights GoalFree.BlockWeights q (GoalFree.threeWaysWith v) b`
* `q`: the exponent (implicit), with `hq`: at least 1
* `θ`: the number whose power of order `q` is 1/2 (implicit), with `θ0`, `hθ`
* `v`: the volume of the third outcome
* `b`: the weights (implicit), with `h`: admissible

The result is the two inequalities. -/
theorem mixed_threeWaysWith {θ : ℝ} (hq : 1 ≤ q) (θ0 : 1 / 2 < θ)
    (hθ : θ ^ q = 1 / 2) (v : ℝ) {b : Fin 3 → ℝ}
    (h : MixedWeights BlockWeights q (threeWaysWith v) b) :
    1 ≤ b 0 + b 1 ∧ (2 * θ - 1) * (1 - b 2) ≤ b 0 + b 1 - 1 := by
  obtain ⟨d, hd, h⟩ := h
  change Fin 3 → ℝ at d
  have h' : ∀ y : Fin 3, d y ≤ b y := h
  have pair : ∀ {e : Fin 3 → ℝ}, BlockWeights (threeWaysWith v) e → ∀ i j : Fin 3, i ≠ j →
      1 ≤ e i + e j := by
    intro e he i j hij
    have hB : Blocks (threeWaysWith v) (show Finset (Fin 3) from {i, j}) := by
      intro k
      change Fin 3 at k
      show ∃ y : Fin 3, y ∈ ({i, j} : Finset (Fin 3)) ∧ ¬(if y = k then (0 : ℝ) else 1 / 2) = 0
      by_cases hk : i = k
      · refine ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [ite_eq_right fun h => hij (hk.trans h.symm)]
        norm_num
      · refine ⟨i, Finset.mem_insert_self _ _, ?_⟩
        rw [ite_eq_right hk]
        norm_num
    exact (he.2 _ hB).trans (Finset.sum_pair hij).le
  have : convexHull ℝ (RootWeights BlockWeights q (threeWaysWith v)) ⊆ {d : Fin 3 → ℝ |
      1 ≤ d 0 + d 1 ∧ (2 * θ - 1) * (1 - d 2) ≤ d 0 + d 1 - 1} := by
    refine convexHull_min (fun d hd => ?_) ?_
    · change Fin 3 → ℝ at d
      exact root_three hq θ0 hθ (hd.1 (0 : Fin 3)) (hd.1 (1 : Fin 3)) (hd.1 (2 : Fin 3))
        (pair hd.2 0 1 (by decide)) (pair hd.2 0 2 (by decide)) (pair hd.2 1 2 (by decide))
    · intro d hd d' hd' x x' hx hx' hxx
      change Fin 3 → ℝ at d d'
      obtain ⟨h1, h2⟩ := hd
      obtain ⟨h1', h2'⟩ := hd'
      have b1 := mul_le_mul_of_nonneg_left h1 hx
      have b1' := mul_le_mul_of_nonneg_left h1' hx'
      have b2 := mul_le_mul_of_nonneg_left h2 hx
      have b2' := mul_le_mul_of_nonneg_left h2' hx'
      refine ⟨?_, ?_⟩
      · show 1 ≤ x * d 0 + x' * d' 0 + (x * d 1 + x' * d' 1)
        linarith
      · show (2 * θ - 1) * (1 - (x * d 2 + x' * d' 2))
          ≤ x * d 0 + x' * d' 0 + (x * d 1 + x' * d' 1) - 1
        have e : (2 * θ - 1) * (1 - (x * d 2 + x' * d' 2))
            = x * ((2 * θ - 1) * (1 - d 2)) + x' * ((2 * θ - 1) * (1 - d' 2)) := by
          rw [← eq_sub_iff_add_eq'] at hxx
          rw [hxx]
          ring
        rw [e]
        linarith
  obtain ⟨h1, h2⟩ := this hd
  have a0 := h' 0
  have a1 := h' 1
  have a2 := h' 2
  refine ⟨by linarith, le_trans ?_ (h2.trans (by linarith))⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- a lower bound for the loss of the second family on this example.

* `hq`, `θ0`, `hθ`: `1 ≤ q`; `1 / 2 < θ`; `θ ^ q = 1 / 2`
* `h0`, `hv`, `hv'`: `0 < ρ`; `0 < v`; `v = (1 / 2) ^ ρ * (2 * θ - 1)`
* `q`: the exponent (implicit), with `hq`: at least 1
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays
* `θ`: the number whose power of order `q` is 1/2 (implicit), with `θ0`, `hθ`
* `v`: the volume of the third outcome (implicit), with `hv`: positive, `hv'`: its value

The result is the inequality. -/
theorem mixed_loss_threeWaysWith {θ : ℝ} (hq : 1 ≤ q) (θ0 : 1 / 2 < θ)
    (hθ : θ ^ q = 1 / 2) (h0 : 0 < ρ) (s : ℝ) {v : ℝ} (hv : 0 < v)
    (hv' : v = (1 / 2) ^ ρ * (2 * θ - 1)) :
    2 * (1 / 2) ^ (1 + ρ) + v
      ≤ weightLoss (MixedWeights BlockWeights q) ρ s (threeWaysWith v) := by
  have hA := blockWeights_rule.mixed hq
  refine hA.le_loss (ok_threeWaysWith hv) fun b hb => ?_
  change Fin 3 → ℝ at b
  have b0 : ∀ y : Fin 3, 0 ≤ b y := hA.nonneg hb
  obtain ⟨h1, h2⟩ := mixed_threeWaysWith hq θ0 hθ v hb
  rw [weightSum_threeWaysWith]
  have p1 : 1 ≤ 1 + ρ := by linarith
  have half : ∀ x : ℝ, 0 ≤ x →
      (1 / 2 : ℝ) ^ (1 + ρ) * (1 + (1 + ρ) * (2 * x - 1)) ≤ x ^ (1 + ρ) := fun x hx => by
    have h := one_add_mul_self_le_rpow_one_add (s := 2 * x - 1) (by linarith) p1
    refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num) _)).trans (le_of_eq ?_)
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    congr 1
    ring
  have h3 := half _ (b0 0)
  have h4 := half _ (b0 1)
  have h5 := one_add_mul_self_le_rpow_one_add (s := b 2 - 1) (by linarith [b0 2]) p1
  rw [add_sub_cancel] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hv.le
  have e : (1 / 2 : ℝ) ^ (1 + ρ) = 1 / 2 * (1 / 2) ^ ρ := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have c0 : (0 : ℝ) < (1 / 2) ^ ρ := Real.rpow_pos_of_pos (by norm_num) _
  have h7 : v * (1 - b 2) ≤ (1 / 2) ^ ρ * (b 0 + b 1 - 1) := by
    rw [hv', mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 c0.le
  have h8 := mul_le_mul_of_nonneg_left h7 (zero_le_one.trans p1)
  rw [e] at h3 h4 ⊢
  nlinarith

/-! ### The two families differ -/

/-- the smaller loss gives the greater power.

* `hA`, `h0`, `hS`: `GoalFree.WeightRule A`; `0 < ρ`; `S.Ok`
* `h`: `GoalFree.weightLoss A ρ s S < GoalFree.weightLoss A' ρ s S`
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit)
* `A`, `A'`: the two rules (implicit), with `hA`: the first fits the ways in which situations are
  put together, `h`: it has the smaller loss
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem WeightRule.power_lt {A A' : ∀ S : Situation, (S.Out → ℝ) → Prop} (hA : WeightRule A)
    (h0 : 0 < ρ) {S : Situation} (hS : S.Ok) (h : weightLoss A ρ s S < weightLoss A' ρ s S) :
    weightPower A' ρ s S < weightPower A ρ s S :=
  mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two (hA.loss_pos h0 s hS) h)
    (neg_lt_zero.2 (one_div_pos.2 h0))

/-- the number whose power of order 3/2 is 1/2 lies between 1/2 and 2/3.

The result is the existence of this number. -/
theorem exists_root : ∃ θ : ℝ, 1 / 2 < θ ∧ θ < 2 / 3 ∧ θ ^ (3 / 2 : ℝ) = 1 / 2 := by
  have h : ((1 / 2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨(1 / 2) ^ (2 / 3 : ℝ), ?_, ?_, h⟩
  · have := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (show (2 / 3 : ℝ) < 1 by norm_num)
    rwa [Real.rpow_one] at this
  · by_contra hn
    have h1 := Real.rpow_le_rpow (by norm_num) (not_lt.1 hn) (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    rw [h] at h1
    have h2 : ((2 / 3 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 8 / 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (0 : ℝ) ≤ (2 / 3) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith

/-- for equal volumes the second family with `q = 3/2` is above the least metric.

* `hβ`: `β < 0`
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays

The result is the inequality. -/
theorem mixedPossible_threeWays {β : ℝ} (hβ : β < 0) (s : ℝ) :
    leastPossible β s threeWays < mixedPossible (3 / 2) β s threeWays := by
  have h0 : 0 < -β := neg_pos.2 hβ
  obtain ⟨θ, θ0, θ1, hθ⟩ := exists_root
  have hA := blockWeights_rule.mixed (q := 3 / 2) (by norm_num)
  have hb : MixedWeights BlockWeights (3 / 2) threeWays fun _ => θ := by
    refine ⟨fun _ => θ, subset_convexHull ℝ _ ⟨fun _ => by linarith, ?_⟩, fun _ => le_rfl⟩
    simp only [hθ]
    exact half_threeWays
  refine hA.power_lt h0 ok_threeWays (lt_of_le_of_lt (b := 3 * θ ^ (1 + -β)) ?_
    (lt_of_lt_of_le ?_ (plan_threeWays h0 s)))
  · refine (hA.loss_le ok_threeWays hb).trans
      (le_of_eq ((weightSum_threeWays (-β) s _).trans ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by linarith) θ1 (by linarith))
      (by norm_num)

/-- for some small volume of the third outcome it is below every member of the first family with `r
> 1`.

* `hβ`: `β < 0`
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays

The result is the existence of the volume. -/
theorem mixedPossible_threeWaysWith {β : ℝ} (hβ : β < 0) (s : ℝ) :
    ∃ v : ℝ, 0 < v ∧ ∀ r : ℝ, 1 < r →
      mixedPossible (3 / 2) β s (threeWaysWith v) < betweenPossible r β s (threeWaysWith v) := by
  have h0 : 0 < -β := neg_pos.2 hβ
  obtain ⟨θ, θ0, θ1, hθ⟩ := exists_root
  have hv : 0 < (1 / 2 : ℝ) ^ (-β) * (2 * θ - 1) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
  refine ⟨_, hv, fun r hr => ?_⟩
  have l := mixed_loss_threeWaysWith (q := 3 / 2) (by norm_num) θ0 hθ h0 s hv rfl
  obtain ⟨v, hv'⟩ : ∃ v, v = (1 / 2 : ℝ) ^ (-β) * (2 * θ - 1) := ⟨_, rfl⟩
  rw [← hv'] at l hv ⊢
  have hB := costWeights_rule hr.le
  refine hB.power_lt h0 (ok_threeWaysWith hv) (lt_of_lt_of_le ?_ l)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max (1 / 2) (2 ^ (1 / r) - 1) := ⟨_, rfl⟩
  have c0 : 1 / 2 ≤ c := hc ▸ le_max_left _ _
  have c1 : c < 1 := by
    have h1 := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) one_lt_two
      ((div_lt_one (one_pos.trans hr)).2 hr)
    rw [Real.rpow_one] at h1
    exact hc ▸ max_lt (by norm_num) (by linarith)
  refine (hB.loss_le (ok_threeWaysWith hv) (costWeights_threeWaysWith hr.le v c0
    (hc ▸ le_max_right _ _))).trans_lt (lt_of_le_of_lt (weightSum_threeWaysWith (-β) s v _).le ?_)
  have h2 : c ^ (1 + -β) < 1 := Real.rpow_lt_one (by linarith) c1 (by linarith)
  have h3 : v * c ^ (1 + -β) < v := mul_lt_of_lt_one_right hv h2
  have e : (if (0 : Fin 3) = 2 then c else 1 / 2) ^ (1 + -β)
      + (if (1 : Fin 3) = 2 then c else 1 / 2) ^ (1 + -β)
      + v * (if (2 : Fin 3) = 2 then c else 1 / 2) ^ (1 + -β)
      = 2 * (1 / 2) ^ (1 + -β) + v * c ^ (1 + -β) := by
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, two_mul]
  refine lt_of_le_of_lt e.le ?_
  linarith

/-- **the first family does not contain all metrics of this kind**, for each order below 0 and each
rate.

* `hβ`, `hs`: `β < 0`; `0 ≤ s`
* `s`: the rate of the delays (implicit), with `hs`: not negative
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0

The result: some metric of this kind is neither the greatest one nor a member of the first family.
-/
theorem onlyPossible_others {β : ℝ} (hβ : β < 0) (hs : 0 ≤ s) :
    ∃ X, OnlyPossibleMetric β s X ∧ X ≠ mostPossible β s ∧
      ∀ r, 1 ≤ r → X ≠ betweenPossible r β s := by
  obtain ⟨v, hv, h⟩ := mixedPossible_threeWaysWith hβ s
  refine ⟨_, mixedPossible_metric (q := 3 / 2) (by norm_num) hβ hs, fun e => ?_, fun r hr e => ?_⟩
  · have h1 := h 2 one_lt_two
    rw [e] at h1
    exact absurd ((betweenPossible_metric one_le_two hβ hs).between hβ (ok_threeWaysWith hv)).2
      (not_le.2 h1)
  · rcases eq_or_lt_of_le hr with h1 | h1
    · have h2 := mixedPossible_threeWays hβ s
      rw [e, ← h1, betweenPossible_one hβ hs ok_threeWays] at h2
      exact lt_irrefl _ h2
    · have h2 := h r h1
      rw [e] at h2
      exact lt_irrefl _ h2

/-- **the metrics of this kind are not ordered**: there are two of them, and each gives more power
than the other in some situation.

* `hβ`, `hs`: `β < 0`; `0 ≤ s`
* `s`: the rate of the delays (implicit), with `hs`: not negative
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0

The result is the existence of the two metrics and the two situations. -/
theorem onlyPossible_incomparable {β : ℝ} (hβ : β < 0) (hs : 0 ≤ s) :
    ∃ X Y, OnlyPossibleMetric β s X ∧ OnlyPossibleMetric β s Y ∧
      ∃ S T : Situation, S.Ok ∧ T.Ok ∧ X S < Y S ∧ Y T < X T := by
  obtain ⟨v, hv, h⟩ := mixedPossible_threeWaysWith hβ s
  have h1 := mixedPossible_threeWays hβ s
  rw [← betweenPossible_one hβ hs ok_threeWays] at h1
  have h2 := (betweenPossible_continuousOn hβ s ok_threeWays 1 Set.self_mem_Ici).mono
    Set.Ioi_subset_Ici_self
  obtain ⟨r, hr, r1⟩ := ((h2.eventually (gt_mem_nhds h1)).and self_mem_nhdsWithin).exists
  exact ⟨_, _, betweenPossible_metric (le_of_lt r1) hβ hs,
    mixedPossible_metric (q := 3 / 2) (by norm_num) hβ hs, threeWays, threeWaysWith v,
    ok_threeWays, ok_threeWaysWith hv, hr, h r r1⟩

end GoalFree

end SafeAgents
