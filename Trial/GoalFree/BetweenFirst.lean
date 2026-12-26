import Trial.GoalFree.BetweenOrder

/-!
# The first-order condition for the family of metrics (trial, for review)

`betweenPower β ζ r` is a greatest value, over the laws `p` on the plans, of a sum of concave
powers. At a best law no small step towards one single plan raises the sum. This gives for each plan
an inequality that is linear in its terms:

* `power_sum_first`: the condition for any sum `∑_y w_y (∑_i p_i A_i(y))^(1−β)`;
* `exists_betweenFirst`: a best law for the metric, with the condition.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {β ζ : ℝ}

/-- a power with an exponent between 0 and 1 lies below its tangents.

* `β`, `x`, `z`: a number (implicit)
* `h0`, `h1`, `hx`, `hz`: `0 < β`; `β < 1`; `0 ≤ x`; `0 < z`
* `β` (implicit), with `h0`, `h1`: between 0 and 1; the exponent is `1 − β`
* `x` (implicit), with `hx`: not negative
* `z` (implicit), with `hz`: positive; the tangent touches there

The result is the inequality. -/
theorem rpow_le_tangent (h0 : 0 < β) (h1 : β < 1) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    x ^ (1 - β) ≤ z ^ (1 - β) + (1 - β) * ((x - z) * z ^ (-β)) := by
  have h := rpow_one_add_le_one_add_mul_self (s := x / z - 1)
    (by linarith [div_nonneg hx hz.le]) (sub_pos.2 h1).le (by linarith : 1 - β ≤ 1)
  rw [add_sub_cancel, Real.div_rpow hx hz.le, div_le_iff₀ (Real.rpow_pos_of_pos hz _)] at h
  refine h.trans (le_of_eq ?_)
  have e : z ^ (1 - β) = z * z ^ (-β) := by
    rw [sub_eq_add_neg, Real.rpow_add hz, Real.rpow_one]
  rw [e]
  field_simp

/-- **the first-order condition at a best law**, for a sum of concave powers of means.

* `[Fintype ι]`, `[Fintype Ω]`: `ι` is finite; `Ω` is finite
* `β`: a number (implicit)
* `h0`, `h1`, `hw`, `hA`: `0 < β`; `β < 1`; `∀ (y : Ω), 0 < w y`; `∀ (i : ι) (y : Ω), 0 ≤ A i y`
* `hp`: `GoalFree.IsLaw p`
* `hmax`: `∀ (q : ι → ℝ), GoalFree.IsLaw q → ∑ y, w y * (∑ j, q j * A j y) ^ (1 - β) ≤ ∑ y, w y * (∑
  j, p j * A j y) ^ (1 - β)`
* `ι`, `Ω`: the plans and the outcomes, finitely many (implicit)
* `β` (implicit), with `h0`, `h1`: between 0 and 1; the exponent is `1 − β`
* `w`: the weights (implicit), with `hw`: positive
* `A`: the terms that are averaged (implicit), with `hA`: not negative
* `p`: the law (implicit), with `hp`: a law, `hmax`: no other law gives a greater sum
* `i`: a plan

The result: the plan adds nothing where the mean is 0; and the sum that is linear in its terms is at
most the greatest sum. -/
theorem power_sum_first {ι Ω : Type} [Fintype ι] [Fintype Ω] (h0 : 0 < β) (h1 : β < 1)
    {w : Ω → ℝ} (hw : ∀ y, 0 < w y) {A : ι → Ω → ℝ} (hA : ∀ i y, 0 ≤ A i y) {p : ι → ℝ}
    (hp : IsLaw p) (hmax : ∀ q, IsLaw q → ∑ y, w y * (∑ j, q j * A j y) ^ (1 - β)
      ≤ ∑ y, w y * (∑ j, p j * A j y) ^ (1 - β)) (i : ι) :
    (∀ y, ∑ j, p j * A j y = 0 → A i y = 0) ∧
      ∑ y, w y * (A i y * (∑ j, p j * A j y) ^ (-β))
        ≤ ∑ y, w y * (∑ j, p j * A j y) ^ (1 - β) := by
  classical
  have e0 : 0 < 1 - β := sub_pos.2 h1
  set B : Ω → ℝ := fun y => ∑ j, p j * A j y with hB
  have B0 : ∀ y, 0 ≤ B y := fun y => Finset.sum_nonneg fun j _ => mul_nonneg (hp.1 j) (hA j y)
  set F : ℝ := ∑ y, w y * B y ^ (1 - β) with hF
  have F0 : 0 ≤ F := Finset.sum_nonneg fun y _ => mul_nonneg (hw y).le (Real.rpow_nonneg (B0 y) _)
  -- a step of size `s` towards the plan `i`
  have step : ∀ s : ℝ, 0 < s → s < 1 →
      ∑ y, w y * (A i y * ((1 - s) * B y + s * A i y) ^ (-β)) ≤ (1 - s) ^ (-β) * F := by
    intro s s0 s1
    have t0 : 0 < 1 - s := sub_pos.2 s1
    have hq : IsLaw fun j => (1 - s) * p j + s * if j = i then 1 else 0 := by
      refine ⟨fun j => add_nonneg (mul_nonneg t0.le (hp.1 j)) (mul_nonneg s0.le ?_), ?_⟩
      · split_ifs
        exacts [zero_le_one, le_rfl]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
        simp
    have eZ : ∀ y, ∑ j, ((1 - s) * p j + s * if j = i then 1 else 0) * A j y
        = (1 - s) * B y + s * A i y := fun y => by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hB]
    have h := hmax _ hq
    simp only [eZ] at h
    have Z0 : ∀ y, 0 ≤ (1 - s) * B y + s * A i y := fun y =>
      add_nonneg (mul_nonneg t0.le (B0 y)) (mul_nonneg s0.le (hA i y))
    -- the tangent at the new point
    have tan : ∀ y, B y ^ (1 - β) ≤ ((1 - s) * B y + s * A i y) ^ (1 - β)
        + (1 - β) * (s * (B y - A i y) * ((1 - s) * B y + s * A i y) ^ (-β)) := fun y => by
      rcases (Z0 y).eq_or_lt with hz | hz
      · have b : B y = 0 := by
          by_contra hb
          have := mul_pos t0 (lt_of_le_of_ne (B0 y) (Ne.symm hb))
          linarith [mul_nonneg s0.le (hA i y)]
        have a : A i y = 0 := by
          by_contra ha
          have := mul_pos s0 (lt_of_le_of_ne (hA i y) (Ne.symm ha))
          linarith [mul_nonneg t0.le (B0 y)]
        simp [b, a]
      · refine (rpow_le_tangent h0 h1 (B0 y) hz).trans (le_of_eq ?_)
        ring
    have sum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (tan y) (hw y).le
    simp only [mul_add, Finset.sum_add_distrib] at sum
    have key : 0 ≤ ∑ y, w y * ((1 - β) * (s * (B y - A i y)
        * ((1 - s) * B y + s * A i y) ^ (-β))) := by linarith [sum, h]
    have key2 : ∑ y, w y * ((1 - β) * (s * (B y - A i y) * ((1 - s) * B y + s * A i y) ^ (-β)))
        = (1 - β) * s * (∑ y, w y * (B y * ((1 - s) * B y + s * A i y) ^ (-β))
          - ∑ y, w y * (A i y * ((1 - s) * B y + s * A i y) ^ (-β))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [key2] at key
    have le1 := sub_nonneg.1 (nonneg_of_mul_nonneg_right key (mul_pos e0 s0))
    refine le1.trans ?_
    rw [hF, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (hw y).le) (mul_left_comm (w y) _ _)
    rcases (B0 y).eq_or_lt with hb | hb
    · rw [← hb, zero_mul, Real.zero_rpow e0.ne', mul_zero]
    · have : B y ^ (1 - β) = B y * B y ^ (-β) := by
        rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_one]
      rw [this, mul_left_comm, ← Real.mul_rpow t0.le hb.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos t0 hb)
        (le_add_of_nonneg_right (mul_nonneg s0.le (hA i y))) (neg_nonpos.2 h0.le)) hb.le
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have lim0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have limR : Tendsto (fun s : ℝ => (1 - s) ^ (-β) * F) (𝓝[>] 0) (𝓝 F) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub lim0
    rw [sub_zero] at h
    have h2 := (h.rpow_const (p := -β) (Or.inl one_ne_zero)).mul_const F
    rwa [Real.one_rpow, one_mul] at h2
  have zero : ∀ y, B y = 0 → A i y = 0 := by
    intro y hy
    by_contra ha
    have a0 : 0 < A i y := lt_of_le_of_ne (hA i y) (Ne.symm ha)
    -- the term of `y` alone, times `s ^ β`
    have le : ∀ᶠ s in 𝓝[>] (0 : ℝ), w y * A i y ^ (1 - β) ≤ s ^ β * ((1 - s) ^ (-β) * F) :=
      ev.mono fun s ⟨s0, s1⟩ => by
        have h := (Finset.single_le_sum (f := fun y => w y * (A i y
          * ((1 - s) * B y + s * A i y) ^ (-β))) (fun y _ => mul_nonneg (hw y).le (mul_nonneg
            (hA i y) (Real.rpow_nonneg (add_nonneg (mul_nonneg (sub_pos.2 s1).le (B0 y))
              (mul_nonneg s0.le (hA i y))) _))) (Finset.mem_univ y)).trans (step s s0 s1)
        simp only [hy, mul_zero, zero_add] at h
        have h2 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg s0.le β)
        refine le_trans (le_of_eq ?_) h2
        rw [Real.mul_rpow s0.le a0.le, sub_eq_add_neg, Real.rpow_add a0, Real.rpow_one]
        have : s ^ β * s ^ (-β) = 1 := by
          rw [← Real.rpow_add s0, add_neg_cancel, Real.rpow_zero]
        linear_combination -(w y * A i y * A i y ^ (-β)) * this
    have lim : Tendsto (fun s : ℝ => s ^ β * ((1 - s) ^ (-β) * F)) (𝓝[>] 0) (𝓝 0) := by
      have h := (lim0.rpow_const (p := β) (Or.inr h0.le)).mul limR
      rwa [Real.zero_rpow h0.ne', zero_mul] at h
    exact absurd (ge_of_tendsto lim le)
      (not_le.2 (mul_pos (hw y) (Real.rpow_pos_of_pos a0 _)))
  refine ⟨zero, le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun y _ => ?_) limR
    (ev.mono fun s hs => step s hs.1 hs.2)⟩
  refine tendsto_const_nhds.mul ?_
  rcases (B0 y).eq_or_lt with hb | hb
  · simp only [zero y hb.symm, zero_mul]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.mul ?_
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub lim0).mul_const (B y)).add
      (lim0.mul_const (A i y))
    rw [sub_zero, one_mul, zero_mul, add_zero] at h
    exact h.rpow_const (Or.inl hb.ne')

/-- **a best law for the metrics between `regKlyubin ζ r` and `ζ` times the individual
power, with its first-order condition.**

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: a situation (implicit)
* `h0`, `h1`, `hζ`, `hS`: `0 < β`; `β < 1`; `1 ≤ ζ`; `S.Ok`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S` (implicit), with `hS`: a proper situation

The result: a law on the plans with the greatest sum, such that each plan is impossible where the
mean `∑_j p_j M_j(y)^t` is 0, and the sum that is linear in `M_i(y)^t` is at most the greatest sum.
Here `t = (1 + (ζ − 1) β) / (1 − β)`. -/
theorem exists_betweenFirst (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) : ∃ p : S.menu.Opt → ℝ, IsLaw p ∧ betweenValue β ζ r S = betweenSum β ζ r S p ∧
      ∀ i, (∀ y, ∑ j, p j * S.menu.law j y ^ ((1 + (ζ - 1) * β) / (1 - β)) = 0 →
          S.menu.law i y = 0) ∧
        ∑ y, outWeight ζ r S y ^ β * (S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β))
          * (∑ j, p j * S.menu.law j y ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (-β))
          ≤ betweenValue β ζ r S := by
  have t1 := one_lt_betweenOrder h0 h1 hζ
  have t0 := one_pos.trans t1
  have z0 := zero_le_one.trans (one_le_betweenExp h0.le hζ)
  obtain ⟨p, hp, e⟩ := exists_orderValue t0 z0 (ζ * r * β / (1 + (ζ - 1) * β)) S
  rw [← betweenValue_eq_orderValue h0 h1 hζ r hS, ← betweenSum_eq_orderSum h0 h1 hζ r hS hp.1] at e
  refine ⟨p, hp, e, fun i => ?_⟩
  have h := power_sum_first h0 h1 (w := fun y => outWeight ζ r S y ^ β)
    (fun y => Real.rpow_pos_of_pos (outWeight_pos ζ r hS y) _)
    (A := fun i y => S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β)))
    (fun i y => Real.rpow_nonneg (law_nonneg hS y i) _) hp (fun q hq => ?_) i
  · refine ⟨fun y hy => ?_, h.2.trans (le_of_eq e.symm)⟩
    by_contra hw
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (law_nonneg hS y i) (Ne.symm hw)) _).ne' (h.1 y hy)
  · show betweenSum β ζ r S q ≤ betweenSum β ζ r S p
    rw [← e, betweenSum_eq_orderSum h0 h1 hζ r hS hq.1, betweenValue_eq_orderValue h0 h1 hζ r hS]
    exact orderSum_le t0 z0 _ hq

end GoalFree

end SafeAgents
