import Trial.Rules.RoughSteps
import Trial.Power.RoughShift

/-!
# What wrong volumes, missing waypoints and misplaced chance cost in a single step

By `RoughSteps.lean` the errors of single steps add up, whatever they come from. This file says how
large they are for three kinds of errors of a model. Let `V` be the count before a move and `W_y`
the counts after it, both in one of the two hierarchies.

* **Volumes** that are right up to the factor `2^d` cost at most `|1 − ζ| d / ζ` bits per move.
* **Missing waypoints** that make up at most the share `δ < 1` of the count, `∑_y v_y^(1−ζ) q_y^ζ
  W_y ≤ δ V` over the missing ones, cost at most `(1/ζ) log₂ (1/(1 − δ))` bits per move
  (`OtherWays`). The same bound holds for waypoints that a model has and that do not exist.
* **Misplaced chance**: let `d_y` be the difference of the two chances of the waypoint `y`. What
  counts is the count that these differences alone would give, `D = ∑_y v_y^(1−ζ) d_y^ζ W_y`. If
  `D ≤ δ^ζ V` for `ζ ≥ 1`, or `D ≤ δ V` for `ζ ≤ 1`, the error is at most `log₂ (1/(1 − δ))` bits,
  divided by `ζ` in the second case (`OtherChances`). For the long-term level the expected value
  counts in the same way.

So in each case one compares what is wrong in this move, valued by what can be done afterwards, with
what can be done altogether. The last part of the file is about the direction: a model that only
lacks waypoints shows too little power, for everybody and for all together, now and in the long run
(`steps_below`).
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Rough

/-! ### Numbers -/

/-- **The bits that are lost with the share `δ`**: `log₂ (1/(1 − δ))`.

* `δ`: the share

The result is a number of bits. -/
noncomputable def bitsLost (δ : ℝ) : ℝ := -Real.logb 2 (1 - δ)

/-- the factor that belongs to these bits.

* `δ`: the share (implicit)
* `h1`: it is less than 1

The result: `2^(bitsLost δ) = 1/(1 − δ)`. -/
theorem two_rpow_bitsLost {δ : ℝ} (h1 : δ < 1) : (2 : ℝ) ^ bitsLost δ = 1 / (1 - δ) := by
  have h2 : 0 < 1 - δ := by linarith
  rw [bitsLost, Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) h2, one_div]

/-- one never loses a negative number of bits.

* `δ`: the share (implicit)
* `h0`, `h1`: it is at least 0 and less than 1

The result is the inequality. -/
theorem bitsLost_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : 0 ≤ bitsLost δ := by
  rw [bitsLost, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (by linarith) (by linarith)

/-- a number that is wrong by at most the share `δ` is right up to these bits.

* `δ`, `x`, `y`: the share and the two numbers (implicit)
* `h0`, `h1`: the share is at least 0 and less than 1
* `hx`: the first number is not negative
* `h`: the difference is at most the share `δ` of the first number

The result: the two numbers are right up to the factor `1/(1 − δ)`. -/
theorem upto_share {δ x y : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hx : 0 ≤ x) (h : |x - y| ≤ δ * x) :
    Upto (bitsLost δ) x y := by
  have h2 : 0 < 1 - δ := by linarith
  obtain ⟨a1, a2⟩ := abs_le.1 h
  unfold Upto
  rw [two_rpow_bitsLost h1, one_div_mul_eq_div, one_div_mul_eq_div, le_div_iff₀ h2,
    le_div_iff₀ h2]
  refine ⟨by linarith, ?_⟩
  have h3 : y * (1 - δ) ≤ (1 + δ) * x * (1 - δ) := mul_le_mul_of_nonneg_right (by linarith) h2.le
  have h4 := mul_nonneg (mul_nonneg h0 h0) hx
  linarith

/-- a power of two numbers that are right up to a factor, for an exponent of either sign.

* `d`, `x`, `y`: the bits and the two numbers (implicit)
* `h`: they are right up to `2^d`
* `hx`, `hy`: they are not negative
* `r`: the exponent

The result: the powers are right up to `2^(|r| d)`. -/
theorem Upto.rpow_either {d x y : ℝ} (h : Upto d x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℝ) :
    Upto (|r| * d) (x ^ r) (y ^ r) := by
  rcases hx.eq_or_lt with rfl | hx'
  · have h1 : y = 0 := le_antisymm (by simpa using h.2) hy
    subst h1
    unfold Upto
    by_cases hr : r = 0
    · subst hr
      simp
    · simp [Real.zero_rpow hr]
  · have hy' : 0 < y := by
      refine hy.lt_of_ne fun e => ?_
      have := h.1
      rw [← e, mul_zero] at this
      linarith
    rw [upto_iff (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _),
      Real.logb_rpow_eq_mul_logb_of_pos hx', Real.logb_rpow_eq_mul_logb_of_pos hy', ← mul_sub,
      abs_mul]
    exact mul_le_mul_of_nonneg_left ((upto_iff hx' hy').1 h) (abs_nonneg _)

section Sums

variable {Y : Type} {t : Finset Y} {c q q' : Y → ℝ} {ζ δ : ℝ}

/-- **The triangle inequality for counts**, for `ζ ≥ 1`: the `ζ`-th root of a count grows by at most
the `ζ`-th root of what the differences of the chances alone would give.

* `Y`, `t`: the waypoints: a type and a finite set of it (implicit)
* `c`: for each waypoint its volume to the power `1 − ζ`, times the count after it (implicit)
* `q`, `q'`: two chances for each waypoint (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: it is at least 1
* `hc`, `hq`, `hq'`: none of these numbers is negative

The result is the inequality. -/
theorem root_count_le (hζ : 1 ≤ ζ) (hc : ∀ y ∈ t, 0 ≤ c y) (hq : ∀ y ∈ t, 0 ≤ q y)
    (hq' : ∀ y ∈ t, 0 ≤ q' y) :
    (1 + ∑ y ∈ t, c y * q' y ^ ζ) ^ (1 / ζ) ≤
      (1 + ∑ y ∈ t, c y * q y ^ ζ) ^ (1 / ζ) + (∑ y ∈ t, c y * |q y - q' y| ^ ζ) ^ (1 / ζ) := by
  have h0 : 0 < ζ := by linarith
  have key : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → (a ^ (1 / ζ) * b) ^ ζ = a * b ^ ζ := fun a b ha hb => by
    rw [Real.mul_rpow (Real.rpow_nonneg ha _) hb, ← Real.rpow_mul ha, one_div_mul_cancel h0.ne',
      Real.rpow_one]
  let f : Option Y → ℝ := fun o => o.elim 1 fun y => c y ^ (1 / ζ) * q y
  let g : Option Y → ℝ := fun o => o.elim 0 fun y => c y ^ (1 / ζ) * |q y - q' y|
  have hf : ∀ i ∈ insertNone t, 0 ≤ f i := fun i hi => by
    cases i with
    | none => exact zero_le_one
    | some y =>
      have hy := some_mem_insertNone.1 hi
      exact mul_nonneg (Real.rpow_nonneg (hc y hy) _) (hq y hy)
  have hg : ∀ i ∈ insertNone t, 0 ≤ g i := fun i hi => by
    cases i with
    | none => exact le_rfl
    | some y =>
      exact mul_nonneg (Real.rpow_nonneg (hc y (some_mem_insertNone.1 hi)) _) (abs_nonneg _)
  have h1 := Real.Lp_add_le_of_nonneg (insertNone t) hζ hf hg
  have h2 : ∑ i ∈ insertNone t, f i ^ ζ = 1 + ∑ y ∈ t, c y * q y ^ ζ := by
    rw [sum_insertNone]
    congr 1
    · exact Real.one_rpow ζ
    · exact sum_congr rfl fun y hy => key _ _ (hc y hy) (hq y hy)
  have h3 : ∑ i ∈ insertNone t, g i ^ ζ = ∑ y ∈ t, c y * |q y - q' y| ^ ζ := by
    rw [sum_insertNone, show g none ^ ζ = 0 from Real.zero_rpow h0.ne', zero_add]
    exact sum_congr rfl fun y hy => key _ _ (hc y hy) (abs_nonneg _)
  have h4 : 1 + ∑ y ∈ t, c y * q' y ^ ζ ≤ ∑ i ∈ insertNone t, (f i + g i) ^ ζ := by
    rw [sum_insertNone]
    refine add_le_add ?_ (sum_le_sum fun y hy => ?_)
    · exact (by simp [f, g] : (f none + g none) ^ ζ = 1).ge
    · rw [show f (some y) + g (some y) = c y ^ (1 / ζ) * (q y + |q y - q' y|) from
        (mul_add _ _ _).symm, key _ _ (hc y hy) (add_nonneg (hq y hy) (abs_nonneg _))]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hq' y hy) ?_ h0.le) (hc y hy)
      have := neg_abs_le (q y - q' y)
      linarith
  rw [h2, h3] at h1
  refine le_trans (Real.rpow_le_rpow ?_ h4 (by positivity)) h1
  exact add_nonneg zero_le_one (sum_nonneg fun y hy =>
    mul_nonneg (hc y hy) (Real.rpow_nonneg (hq' y hy) _))

/-- **Misplaced chance in one move, for `ζ ≥ 1`**: if the differences of the chances alone would
give at most the count `δ^ζ V`, the count `V` is right up to `ζ log₂ (1/(1 − δ))` bits, and so the
power up to `log₂ (1/(1 − δ))` bits.

* `Y`, `t`: the waypoints: a type and a finite set of it (implicit)
* `c`: for each waypoint its volume to the power `1 − ζ`, times the count after it (implicit)
* `q`, `q'`: two chances for each waypoint (implicit)
* `ζ`, `δ`: the exponent and the share (implicit)
* `hζ`: the exponent is at least 1
* `h0`, `h1`: the share is at least 0 and less than 1
* `hc`, `hq`, `hq'`: none of the other numbers is negative
* `h`: what the differences alone would give

The result: the two counts are right up to this factor. -/
theorem misplaced_above (hζ : 1 ≤ ζ) (h0 : 0 ≤ δ) (h1 : δ < 1) (hc : ∀ y ∈ t, 0 ≤ c y)
    (hq : ∀ y ∈ t, 0 ≤ q y) (hq' : ∀ y ∈ t, 0 ≤ q' y)
    (h : ∑ y ∈ t, c y * |q y - q' y| ^ ζ ≤ δ ^ ζ * (1 + ∑ y ∈ t, c y * q y ^ ζ)) :
    Upto (ζ * bitsLost δ) (1 + ∑ y ∈ t, c y * q y ^ ζ) (1 + ∑ y ∈ t, c y * q' y ^ ζ) := by
  have z0 : 0 < ζ := by linarith
  have pos : ∀ r : Y → ℝ, (∀ y ∈ t, 0 ≤ r y) → 0 < 1 + ∑ y ∈ t, c y * r y ^ ζ := fun r hr =>
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun y hy =>
      mul_nonneg (hc y hy) (Real.rpow_nonneg (hr y hy) _))
  have p1 := pos q hq
  have p2 := pos q' hq'
  have d0 : 0 ≤ ∑ y ∈ t, c y * |q y - q' y| ^ ζ :=
    sum_nonneg fun y hy => mul_nonneg (hc y hy) (Real.rpow_nonneg (abs_nonneg _) _)
  have r1 := root_count_le hζ hc hq hq'
  have r2 := root_count_le hζ hc hq' hq
  simp only [abs_sub_comm (q' _) (q _)] at r2
  have r3 : (∑ y ∈ t, c y * |q y - q' y| ^ ζ) ^ (1 / ζ) ≤
      δ * (1 + ∑ y ∈ t, c y * q y ^ ζ) ^ (1 / ζ) := by
    refine (Real.rpow_le_rpow d0 h (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg h0 _) p1.le, ← Real.rpow_mul h0,
      mul_one_div_cancel z0.ne', Real.rpow_one]
  have back : ∀ x : ℝ, 0 < x → (x ^ (1 / ζ)) ^ ζ = x := fun x hx => by
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel z0.ne', Real.rpow_one]
  have h2 : Upto (bitsLost δ) ((1 + ∑ y ∈ t, c y * q y ^ ζ) ^ (1 / ζ))
      ((1 + ∑ y ∈ t, c y * q' y ^ ζ) ^ (1 / ζ)) := by
    refine upto_share h0 h1 (Real.rpow_nonneg p1.le _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h3 := h2.rpow (Real.rpow_nonneg p1.le _) (Real.rpow_nonneg p2.le _) z0.le
  rwa [back _ p1, back _ p2] at h3

/-- **Misplaced chance in one move, for `0 ≤ ζ ≤ 1`**: if the differences of the chances alone would
give at most the count `δ V`, the count `V` is right up to `log₂ (1/(1 − δ))` bits.

* `Y`, `t`: the waypoints: a type and a finite set of it (implicit)
* `c`: for each waypoint its volume to the power `1 − ζ`, times the count after it (implicit)
* `q`, `q'`: two chances for each waypoint (implicit)
* `ζ`, `δ`: the exponent and the share (implicit)
* `z0`, `z1`: the exponent lies between 0 and 1
* `h0`, `h1`: the share is at least 0 and less than 1
* `hc`, `hq`, `hq'`: none of the other numbers is negative
* `h`: what the differences alone would give

The result: the two counts are right up to this factor. -/
theorem misplaced_below (z0 : 0 ≤ ζ) (z1 : ζ ≤ 1) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hc : ∀ y ∈ t, 0 ≤ c y) (hq : ∀ y ∈ t, 0 ≤ q y) (hq' : ∀ y ∈ t, 0 ≤ q' y)
    (h : ∑ y ∈ t, c y * |q y - q' y| ^ ζ ≤ δ * (1 + ∑ y ∈ t, c y * q y ^ ζ)) :
    Upto (bitsLost δ) (1 + ∑ y ∈ t, c y * q y ^ ζ) (1 + ∑ y ∈ t, c y * q' y ^ ζ) := by
  refine upto_share h0 h1 (add_nonneg zero_le_one (sum_nonneg fun y hy =>
    mul_nonneg (hc y hy) (Real.rpow_nonneg (hq y hy) _))) (le_trans ?_ h)
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hc y hy)]
  exact mul_le_mul_of_nonneg_left (rpow_sub_le_below z0 z1 (hq y hy) (hq' y hy)) (hc y hy)

end Sums

/-- **The misplaced chance of two laws**: for each result the difference of its two chances, without
the sign.

* `α`: the possible results (implicit)
* `μ`, `μ'`: the two laws

The result is a measure on the results. -/
noncomputable def misplacedLaw {α : Type} (μ μ' : Meas ℝ α) : Meas ℝ α :=
  (μ - μ').mapRange (fun x => |x|) abs_zero

/-- **What misplaced chance costs in an expected value**: at most the expected value under the
misplaced chance alone.

* `α`: the possible results (implicit)
* `μ`, `μ'`: the two laws
* `g`: a value for each result (implicit)
* `hg`: it is not negative

The result is the inequality. -/
theorem expect_misplacedLaw {α : Type} (μ μ' : Meas ℝ α) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    |Meas.expect μ g - Meas.expect μ' g| ≤ Meas.expect (misplacedLaw μ μ') g := by
  classical
  have h1 : (misplacedLaw μ μ').support ⊆ μ.support ∪ μ'.support := by
    refine (Finsupp.support_mapRange).trans fun a ha => ?_
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at ha
    rw [mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra h2
    push Not at h2
    exact ha (by rw [h2.1, h2.2, sub_zero])
  rw [expect_eq_sum μ g (t := μ.support ∪ μ'.support) subset_union_left,
    expect_eq_sum μ' g (t := μ.support ∪ μ'.support) subset_union_right, expect_eq_sum _ g h1,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hg a), misplacedLaw, Finsupp.mapRange_apply,
    Finsupp.sub_apply]

/-! ### Two hierarchies that differ in the waypoints or in the chances -/

end Rough

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type}

/-- **The one-step formula of the count over a chosen set of waypoints**: `1 + ∑_y v_y^(1−ζ) q_y^ζ
W(s_y)` over the waypoints of the set.

* `H`, `A`, `Ar`, `ι`, `St`: as in `OpenHier` (implicit)
* `N`: the hierarchy with its numbers
* `q`: the probability of each action of the robot in this move
* `W`: a count for each situation after the move
* `h`: the human player
* `ix`, `up`: the situation before the move: the finest model with its state, and the rest
* `t`: the set of waypoints

The result is a number. -/
noncomputable def stepOver (N : OpenHier H A Ar ι St) (q : Ar → ℝ) (W : Sit ι St → ℝ) (h : H)
    (ix : Σ i, St i) (up : Sit ι St) (t : Finset (Option A × St ix.1)) : ℝ :=
  1 + ∑ y ∈ t, termReal N.par.ζ ((N.base.model ix.1).wayW h y / N.par.p₀)
      (∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
        q a * Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH)) *
    W ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

/-- the discounted chance of a waypoint, if the robot behaves in a given way.

* `H`, `A`, `Ar`, `ι`, `St`: as in `OpenHier` (implicit)
* `N`: the hierarchy with its numbers
* `q`: the probability of each action of the robot in this move
* `h`: the human player who aims at the waypoint
* `ix`: the finest model with its state
* `y`: the waypoint

The result is a number. -/
noncomputable def aimAt (N : OpenHier H A Ar ι St) (q : Ar → ℝ) (h : H) (ix : Σ i, St i)
    (y : Option A × St ix.1) : ℝ :=
  ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
    q a * Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH)

end OpenHier

namespace Rough

variable {H A Ar ι : Type} {St : ι → Type}

/-- **Two hierarchies with the same models, apart from what people can reach.**

* `H`, `A`, `Ar`, `ι`, `St`: as in `OpenHier` (implicit)
* `N`, `N'`: the two hierarchies

The result is the statement that all of the following hold. -/
structure SameWorld (N N' : OpenHier H A Ar ι St) : Prop where
  /-- the exponent `ζ` is the same -/
  zeta : N'.par.ζ = N.par.ζ
  /-- the exponent `ξ` is the same -/
  xi : N'.par.ξ = N.par.ξ
  /-- the exponent `η` is the same -/
  eta : N'.par.η = N.par.η
  /-- the number `β` of the robot's rule is the same -/
  beta : N'.par.β = N.par.β
  /-- the discount rate `ω_H` of the persons is the same -/
  walk : N'.par.ωH = N.par.ωH
  /-- the discount rate `ω_r` of the robot is the same -/
  rate : N'.par.ωr = N.par.ωr
  /-- the same humans count -/
  humans : N'.base.humans = N.base.humans
  /-- the hand-overs are the same -/
  hand : ∀ s, N'.base.hand s = N.base.hand s
  /-- the plays end in the same states -/
  terminal : ∀ i x, (N'.base.model i).terminal x = (N.base.model i).terminal x
  /-- the robot has the same actions in each state -/
  menu : ∀ i x, (N'.base.model i).robotMenu x = (N.base.model i).robotMenu x

/-- **The second hierarchy has other waypoints and other volumes**, and everything else is the same.
It can lack waypoints, and it can have some that do not exist.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `OpenHier`, with finitely many humans (implicit)
* `N`, `N'`: the two hierarchies; the values of the first one are put in
* `p`: the behaviour of the robot in the first hierarchy
* `δ`: the share of the count that the other waypoints make up in one move
* `d`: the error of the volumes, in bits
* `ε₀`: the error at the edge, in bits

The result is the statement that all of the following hold. -/
structure OtherWays [Fintype H] (N N' : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (δ d ε₀ : ℝ) : Prop extends SameWorld N N' where
  /-- a move of the robot leads to the same results -/
  move : ∀ i x a, (N'.base.model i).moveLawOf x a = (N.base.model i).moveLawOf x a
  /-- a person who aims at a waypoint reaches it with the same law -/
  aims : ∀ i h x y a, N'.aimOf i h x y a = N.aimOf i h x y a
  /-- the volumes, measured with the yardstick, are right up to `2^d` -/
  volumes : ∀ i h y, Upto d ((N.base.model i).wayW h y / N.par.p₀)
    ((N'.base.model i).wayW h y / N'.par.p₀)
  /-- the count changes by at most the share `δ` if one takes the waypoints of the second hierarchy
  in this move -/
  ways : ∀ ix up, N.Moves (ix :: up) → ∀ h,
    |N.V p h (ix :: up) - N.stepOver (p (ix :: up)) (N.V p h) h ix up
      ((N'.base.model ix.1).ways h ix.2)| ≤ δ * N.V p h (ix :: up)
  /-- the counts at the edge of the hierarchy are right up to `ε₀` bits of power -/
  edgeV : ∀ h s, Upto (N.par.ζ * ε₀) (N.edgeV h s) (N'.edgeV h s)
  /-- so are the values of `V_L` there -/
  edgeVL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)

/-- **Some chance is in the wrong place in the second hierarchy**, and everything else is the same.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `OpenHier`, with finitely many humans (implicit)
* `N`, `N'`: the two hierarchies; the values of the first one are put in
* `p`: the behaviour of the robot in the first hierarchy
* `δ`: the share that the misplaced chance would give alone
* `ε₀`: the error at the edge, in bits

The result is the statement that all of the following hold. -/
structure OtherChances [Fintype H] (N N' : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (δ ε₀ : ℝ) : Prop extends SameWorld N N' where
  /-- the yardstick is the same -/
  unit : N'.par.p₀ = N.par.p₀
  /-- each human has the same waypoints -/
  ways : ∀ i h x, (N'.base.model i).ways h x = (N.base.model i).ways h x
  /-- the waypoints have the same volumes -/
  volume : ∀ i h y, (N'.base.model i).wayW h y = (N.base.model i).wayW h y
  /-- the differences of the discounted chances alone would give at most the count `δ^ζ V`, or
  `δ V` if `ζ` is smaller than 1 -/
  aims : ∀ ix up, N.Moves (ix :: up) → ∀ h, ∑ y ∈ (N.base.model ix.1).ways h ix.2,
    ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) *
      N.V p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) *
        |N.aimAt (p (ix :: up)) h ix y - N'.aimAt (p (ix :: up)) h ix y| ^ N.par.ζ ≤
      δ ^ max N.par.ζ 1 * N.V p h (ix :: up)
  /-- the misplaced chance of a move of the robot alone would give at most the share `δ` of what the
  move gives, during and after it -/
  move : ∀ ix up, N.Moves (ix :: up) → ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
    Meas.expect (misplacedLaw ((N.base.model ix.1).moveLawOf ix.2 a)
        ((N'.base.model ix.1).moveLawOf ix.2 a)) (fun m =>
      (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * |stayExp N.par.ωr m.1| +
        expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) ≤
      δ * Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)
  /-- the same for the value after the move without a discount -/
  after : ∀ ix up, N.Moves (ix :: up) → ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
    Meas.expect (misplacedLaw ((N.base.model ix.1).moveLawOf ix.2 a)
        ((N'.base.model ix.1).moveLawOf ix.2 a))
      (fun m => N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) ≤ δ * N.stepAfter (N.VL p) ix up a
  /-- the counts at the edge of the hierarchy are right up to `ε₀` bits of power -/
  edgeV : ∀ h s, Upto (N.par.ζ * ε₀) (N.edgeV h s) (N'.edgeV h s)
  /-- so are the values of `V_L` there -/
  edgeVL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)

section Hier

variable [Fintype H] {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {δ d ε₀ : ℝ}

omit [Fintype H] in
/-- the count before a move by its one-step formula.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `p`: the hierarchy and the behaviour (implicit)
* `hN`: it ends, and the robot always has an action
* `ix`, `up`: the situation (implicit)
* `hM`: a move begins there
* `h`: the human player

The result is the equation. -/
theorem V_stepOver (hN : N.Ok) {ix : Σ i, St i} {up : Sit ι St} (hM : N.Moves (ix :: up)) (h : H) :
    N.V p h (ix :: up) = N.stepOver (p (ix :: up)) (N.V p h) h ix up
      ((N.base.model ix.1).ways h ix.2) :=
  OpenHier.V_move hN p h hM.1 hM.2

omit [Fintype H] in
/-- the volume of a waypoint is not negative.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hS`: its numbers make sense
* `i`: the model
* `h`: the human player
* `y`: the waypoint

The result is the inequality. -/
theorem volume_nonneg (hS : N.Sound) (i : ι) (h : H) (y : Option A × St i) :
    0 ≤ (N.base.model i).wayW h y / N.par.p₀ := by
  refine div_nonneg (mul_nonneg ?_ (hS.stateW _ _)) hS.unit
  cases y.1 with
  | none => exact zero_le_one
  | some a => exact hS.actW _ _ a

omit [Fintype H] in
/-- the discounted chance of a waypoint is not negative.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hS`: its numbers make sense
* `q`: the probabilities of the robot's actions (implicit)
* `hq`: they are not negative
* `h`: the human player
* `ix`: the finest model with its state
* `y`: the waypoint

The result is the inequality. -/
theorem aimAt_nonneg (hS : N.Sound) {q : Ar → ℝ} (hq : ∀ a, 0 ≤ q a) (h : H) (ix : Σ i, St i)
    (y : Option A × St ix.1) : 0 ≤ N.aimAt q h ix y :=
  sum_nonneg fun a _ => mul_nonneg (hq a)
    (expect_nonneg (hS.aim _ _ _ _ _) fun _ _ => (Real.exp_pos _).le)

/-- **Other waypoints and other volumes cost at most `(log₂ (1/(1 − δ)) + |1 − ζ| d)/ζ` bits per
move**, and nothing for the long-term level apart from the power of all.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `OtherWays` (implicit)
* `N`, `N'`, `p`, `δ`, `d`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `OtherWays N N' p δ d ε₀`
* `hN`: the first hierarchy ends, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hp`: the behaviour is a law on the actions
* `hd`: the error of the volumes is not negative
* `h0`, `h1`: the share is at least 0 and less than 1

The result: the one-step formulas of the second hierarchy are nearly right. -/
theorem OtherWays.stepNear (h : OtherWays N N' p δ d ε₀) (hN : N.Ok) (hS : N.Sound)
    (hS' : N'.Sound) (hp : N.Laws p) (hd : 0 ≤ d) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    StepNear N N' p ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) 0 ε₀ := by
  have hζ := hS.zeta
  have v1 : ∀ j s, 0 ≤ N.V p j s := fun j s =>
    zero_le_one.trans (OpenHier.one_le_V hN hS hp j s)
  have l1 : ∀ s, 0 ≤ N.VL p s := fun s => (OpenHier.VL_pos hN hS hp s).le
  have e1 : N.par.ζ * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) =
      bitsLost δ + |1 - N.par.ζ| * d := mul_div_cancel₀ _ hζ.ne'
  have e0 : 0 ≤ bitsLost δ + |1 - N.par.ζ| * d :=
    add_nonneg (bitsLost_nonneg h0 h1) (mul_nonneg (abs_nonneg _) hd)
  refine
    { zeta := h.zeta
      xi := h.xi
      eta := h.eta
      beta := h.beta
      humans := h.humans
      hand_none := fun s => by rw [h.hand s]
      terminal := h.terminal
      menu := h.menu
      handV := fun s μ' hμ' j => ?_
      handVL := fun s μ' hμ' => ?_
      moveV := fun ix up hM j => ?_
      moveVL := fun ix up hM => ?_
      after := fun ix up hM a ha => ?_
      edgeV := h.edgeV
      edgeVL := h.edgeVL }
  · rw [e1, ← OpenHier.V_hand hN p j ((h.hand s).symm.trans hμ')]
    exact upto_self e0 (v1 j s)
  · rw [mul_zero, ← OpenHier.VL_hand hN p ((h.hand s).symm.trans hμ')]
    exact upto_self le_rfl (l1 s)
  · rw [e1]
    refine (upto_share h0 h1 (v1 _ _) (h.ways ix up hM j)).trans ?_
    unfold OpenHier.stepOver OpenHier.stepV
    refine (upto_self (mul_nonneg (abs_nonneg _) hd) zero_le_one).add (upto_sum _ fun y _ => ?_)
    have b1 := (((h.volumes ix.1 j y).rpow_either (volume_nonneg hS _ _ _) (volume_nonneg hS' _ _ _)
      (1 - N.par.ζ)).const_mul (mul_nonneg (Real.rpow_nonneg (aimAt_nonneg hS (hp _ hM).1 j ix y)
        N.par.ζ) (v1 j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))))
    simp only [termReal, h.zeta, h.walk, h.aims, h.menu]
    unfold OpenHier.aimAt at b1
    convert b1 using 1 <;> ring
  · rw [mul_zero]
    have b1 : N.VL p (ix :: up) = N'.stepVL (p (ix :: up)) (N.P p (ix :: up)) (N.VL p) ix up := by
      rw [OpenHier.VL_move hN p hM.1 hM.2]
      simp only [OpenHier.stepVL, h.eta, h.rate, h.move, h.menu]
    rw [← b1]
    exact upto_self le_rfl (l1 _)
  · rw [mul_zero]
    have b1 : N'.stepAfter (N.VL p) ix up a = N.stepAfter (N.VL p) ix up a := by
      simp only [OpenHier.stepAfter, h.move]
    rw [b1]
    exact upto_self le_rfl (expect_nonneg (hS.move _ _ hM.2 a ha).1 fun m _ => l1 _)

/-- misplaced chance in one move: what it costs for the count of a person.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `OtherChances` (implicit)
* `N`, `N'`, `p`, `δ`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `OtherChances N N' p δ ε₀`
* `hN`: the first hierarchy ends, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hp`: the behaviour is a law on the actions
* `h0`, `h1`: the share is at least 0 and less than 1
* `ix`, `up`: the situation (implicit)
* `hM`: a move begins there
* `j`: the human player

The result: the one-step formula of the second hierarchy is right up to `log₂ (1/(1 − δ))` bits of
power, divided by `ζ` if `ζ < 1`. -/
theorem OtherChances.count_step (h : OtherChances N N' p δ ε₀) (hN : N.Ok) (hS : N.Sound)
    (hS' : N'.Sound) (hp : N.Laws p) (h0 : 0 ≤ δ) (h1 : δ < 1) {ix : Σ i, St i} {up : Sit ι St}
    (hM : N.Moves (ix :: up)) (j : H) :
    Upto (N.par.ζ * (bitsLost δ / min N.par.ζ 1)) (N.V p j (ix :: up))
      (N'.stepV (p (ix :: up)) (N.V p j) j ix up) := by
  have hζ := hS.zeta
  have v1 : ∀ j s, 0 ≤ N.V p j s := fun j s =>
    zero_le_one.trans (OpenHier.one_le_V hN hS hp j s)
  have c0 : ∀ y ∈ (N.base.model ix.1).ways j ix.2,
      0 ≤ ((N.base.model ix.1).wayW j y / N.par.p₀) ^ (1 - N.par.ζ) *
        N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := fun y _ =>
    mul_nonneg (Real.rpow_nonneg (volume_nonneg hS _ _ _) _) (v1 _ _)
  have q0 := fun y (_ : y ∈ (N.base.model ix.1).ways j ix.2) =>
    aimAt_nonneg hS (hp _ hM).1 j ix y
  have q0' := fun y (_ : y ∈ (N.base.model ix.1).ways j ix.2) =>
    aimAt_nonneg hS' (hp _ hM).1 j ix y
  have f1 : N.V p j (ix :: up) = 1 + ∑ y ∈ (N.base.model ix.1).ways j ix.2,
      ((N.base.model ix.1).wayW j y / N.par.p₀) ^ (1 - N.par.ζ) *
        N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) *
          N.aimAt (p (ix :: up)) j ix y ^ N.par.ζ := by
    rw [V_stepOver hN hM j, OpenHier.stepOver]
    refine congrArg _ (sum_congr rfl fun y _ => ?_)
    rw [termReal, ← OpenHier.aimAt]
    ring
  have f2 : N'.stepV (p (ix :: up)) (N.V p j) j ix up =
      1 + ∑ y ∈ (N.base.model ix.1).ways j ix.2,
        ((N.base.model ix.1).wayW j y / N.par.p₀) ^ (1 - N.par.ζ) *
          N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) *
            N'.aimAt (p (ix :: up)) j ix y ^ N.par.ζ := by
    rw [OpenHier.stepV, h.ways]
    refine congrArg _ (sum_congr rfl fun y _ => ?_)
    rw [termReal, ← OpenHier.aimAt, h.zeta, h.unit, h.volume]
    ring
  have hD := h.aims ix up hM j
  rw [f2]
  rcases le_total 1 N.par.ζ with z1 | z1
  · rw [max_eq_left z1, f1] at hD
    rw [min_eq_right z1, div_one, f1]
    exact misplaced_above z1 h0 h1 c0 q0 q0' hD
  · rw [max_eq_right z1, Real.rpow_one, f1] at hD
    rw [min_eq_left z1, mul_div_cancel₀ _ hζ.ne', f1]
    exact misplaced_below hζ.le z1 h0 h1 c0 q0 q0' hD

/-- misplaced chance in one move: what it costs for `V_L`.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `OtherChances` (implicit)
* `N`, `N'`, `p`, `δ`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `OtherChances N N' p δ ε₀`
* `hN`: the first hierarchy ends, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hp`: the behaviour is a law on the actions
* `h0`, `h1`: the share is at least 0 and less than 1
* `ix`, `up`: the situation (implicit)
* `hM`: a move begins there

The result: the one-step formula of the second hierarchy is right up to `log₂ (1/(1 − δ))` bits. -/
theorem OtherChances.long_step (h : OtherChances N N' p δ ε₀) (hN : N.Ok) (hS : N.Sound)
    (hS' : N'.Sound) (hp : N.Laws p) (h0 : 0 ≤ δ) (h1 : δ < 1) {ix : Σ i, St i} {up : Sit ι St}
    (hM : N.Moves (ix :: up)) :
    Upto (bitsLost δ) (N.VL p (ix :: up))
      (N'.stepVL (p (ix :: up)) (N.P p (ix :: up)) (N.VL p) ix up) := by
  have l1 : ∀ s, 0 ≤ N.VL p s := fun s => (OpenHier.VL_pos hN hS hp s).le
  have p2 : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans hM.2
  rw [OpenHier.VL_move hN p hM.1 hM.2, OpenHier.stepVL, h.eta, h.rate, h.menu]
  refine upto_sum _ fun a ha => Upto.const_mul ?_ ((hp _ hM).1 a)
  have ha' : a ∈ (N'.base.model ix.1).robotMenu ix.2 := by rw [h.menu]; exact ha
  have s0 : ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support, 0 ≤ stayExp N.par.ωr m.1 :=
    fun m hm => OpenHier.stayExp_nonneg hS.rate (hS.dur _ _ hM.2 a ha m hm)
  have s0' : ∀ m ∈ ((N'.base.model ix.1).moveLawOf ix.2 a).support, 0 ≤ stayExp N.par.ωr m.1 :=
    fun m hm => OpenHier.stayExp_nonneg hS.rate (hS'.dur _ _ ht' a ha' m hm)
  set u := (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) with hu
  have u0 : 0 ≤ u := (p2 _).le
  have g0 : ∀ m : ℝ × St ix.1, 0 ≤ u * |stayExp N.par.ωr m.1| +
      expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := fun m =>
    add_nonneg (mul_nonneg u0 (abs_nonneg _)) (mul_nonneg (Real.exp_pos _).le (l1 _))
  have c1 : Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) (fun m =>
      u * stayExp N.par.ωr m.1 +
        expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) =
      Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        u * |stayExp N.par.ωr m.1| +
          expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) :=
    Meas.expect_congr fun m hm => by rw [abs_of_nonneg (s0 m hm)]
  have c2 : Meas.expect ((N'.base.model ix.1).moveLawOf ix.2 a) (fun m =>
      u * stayExp N.par.ωr m.1 +
        expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) =
      Meas.expect ((N'.base.model ix.1).moveLawOf ix.2 a) fun m =>
        u * |stayExp N.par.ωr m.1| +
          expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) :=
    Meas.expect_congr fun m hm => by rw [abs_of_nonneg (s0' m hm)]
  have c3 := h.move ix up hM a ha
  rw [← hu, c1] at c3
  rw [c1, c2]
  exact upto_share h0 h1 (expect_nonneg (hS.move _ _ hM.2 a ha).1 fun m _ => g0 m)
    ((expect_misplacedLaw _ _ g0).trans c3)

/-- **Misplaced chance costs at most `log₂ (1/(1 − δ))` bits per move**, divided by `ζ` if `ζ < 1`,
and by `η` for the long-term level.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `OtherChances` (implicit)
* `N`, `N'`, `p`, `δ`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `OtherChances N N' p δ ε₀`
* `hN`: the first hierarchy ends, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hη`: the exponent `η` is positive
* `hp`: the behaviour is a law on the actions
* `h0`, `h1`: the share is at least 0 and less than 1

The result: the one-step formulas of the second hierarchy are nearly right. -/
theorem OtherChances.stepNear (h : OtherChances N N' p δ ε₀) (hN : N.Ok) (hS : N.Sound)
    (hS' : N'.Sound) (hη : 0 < N.par.η) (hp : N.Laws p) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    StepNear N N' p (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀ := by
  have hζ := hS.zeta
  have b0 := bitsLost_nonneg h0 h1
  have v1 : ∀ j s, 0 ≤ N.V p j s := fun j s =>
    zero_le_one.trans (OpenHier.one_le_V hN hS hp j s)
  have l1 : ∀ s, 0 ≤ N.VL p s := fun s => (OpenHier.VL_pos hN hS hp s).le
  have m0 : 0 < min N.par.ζ 1 := lt_min hζ one_pos
  have e1 : N.par.η * (bitsLost δ / N.par.η) = bitsLost δ := mul_div_cancel₀ _ hη.ne'
  exact
    { zeta := h.zeta
      xi := h.xi
      eta := h.eta
      beta := h.beta
      humans := h.humans
      hand_none := fun s => by rw [h.hand s]
      terminal := h.terminal
      menu := h.menu
      handV := fun s μ' hμ' j => by
        rw [← OpenHier.V_hand hN p j ((h.hand s).symm.trans hμ')]
        exact upto_self (mul_nonneg hζ.le (div_nonneg b0 m0.le)) (v1 j s)
      handVL := fun s μ' hμ' => by
        rw [e1, ← OpenHier.VL_hand hN p ((h.hand s).symm.trans hμ')]
        exact upto_self b0 (l1 s)
      moveV := fun ix up hM j => h.count_step hN hS hS' hp h0 h1 hM j
      moveVL := fun ix up hM => by
        rw [e1]
        exact h.long_step hN hS hS' hp h0 h1 hM
      after := fun ix up hM a ha => by
        rw [e1]
        exact upto_share h0 h1 (expect_nonneg (hS.move _ _ hM.2 a ha).1 fun m _ => l1 _)
          ((expect_misplacedLaw _ _ fun m => l1 _).trans (h.after ix up hM a ha))
      edgeV := h.edgeV
      edgeVL := h.edgeVL }

/-! ### Whole plays -/

omit [Fintype H] in
/-- if only the counts are wrong in the single steps, the long-term level is off by no more than the
power of all.

* `ε`, `ε₀`: the error of a step and the error at the edge (implicit)
* `hε`: the first one is not negative
* `n`: the number of moves left

The result: `longBound ε 0 ε₀ n = ε₀ + n ε`. -/
theorem longBound_zero {ε ε₀ : ℝ} (hε : 0 ≤ ε) (n : ℕ) : longBound ε 0 ε₀ n = ε₀ + n * ε := by
  cases n with
  | zero => simp [longBound]
  | succ n =>
    rw [longBound, max_eq_left hε]
    push_cast
    ring

/-- **Other waypoints and other volumes over a whole play**, if the robot does the same: with at
most `n` moves left every `I_h`, `P` and `L` are right up to
`ε₀ + n (log₂ (1/(1 − δ)) + |1 − ζ| d)/ζ` bits.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`: as in `OtherWays`, with at least one
  human (implicit)
* `N`, `N'`, `p`, `δ`, `d`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `OtherWays N N' p δ d ε₀`
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `hp`: the behaviour is a law on the actions
* `hd`, `he`: the errors of the volumes and at the edge are not negative
* `h0`, `h1`: the share is at least 0 and less than 1
* `s`: the situation

The result: the bounds; `N'.base.rank s` is the number `n`. -/
theorem otherWays_fixed [Nonempty H] (h : OtherWays N N' p δ d ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hp : N.Laws p)
    (hd : 0 ≤ d) (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p j s)| ≤
        ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ)) ∧
      |N.P p s - N'.P p s| ≤
          ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) ∧
        |N.L p s - N'.L p s| ≤
          ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) := by
  have e0 : 0 ≤ (bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ :=
    div_nonneg (add_nonneg (bitsLost_nonneg h0 h1) (mul_nonneg (abs_nonneg _) hd)) hS.zeta.le
  have h2 := steps_fixed (h.stepNear hN hS hS' hp hd h0 h1) hN hN' hS hS' hξ hη e0 le_rfl he hp s
  rwa [longBound_zero e0] at h2

/-- **Misplaced chance over a whole play**, if the robot does the same. Let `b = log₂ (1/(1 − δ))`.
With at most `n` moves left every `I_h` and `P` are right up to `ε₀ + n b/min(ζ, 1)` bits, and `L`
up to `ε₀ + b/min(ζ, 1) + b/η + (n − 1) max(b/min(ζ, 1), b/η)` bits before a move.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`: as in `OtherChances`, with at least one
  human (implicit)
* `N`, `N'`, `p`, `δ`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `OtherChances N N' p δ ε₀`
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `hp`: the behaviour is a law on the actions
* `he`: the error at the edge is not negative
* `h0`, `h1`: the share is at least 0 and less than 1
* `s`: the situation

The result: the bounds; `N'.base.rank s` is the number `n`. -/
theorem otherChances_fixed [Nonempty H] (h : OtherChances N N' p δ ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hp : N.Laws p)
    (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p j s)| ≤
        ε₀ + N'.base.rank s * (bitsLost δ / min N.par.ζ 1)) ∧
      |N.P p s - N'.P p s| ≤ ε₀ + N'.base.rank s * (bitsLost δ / min N.par.ζ 1) ∧
        |N.L p s - N'.L p s| ≤ longBound (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀
          (N'.base.rank s) :=
  steps_fixed (h.stepNear hN hS hS' hη hp h0 h1) hN hN' hS hS' hξ hη
    (div_nonneg (bitsLost_nonneg h0 h1) (lt_min hS.zeta one_pos).le)
    (div_nonneg (bitsLost_nonneg h0 h1) hη.le) he hp s

/-! ### A model that only lacks something shows too little power -/

omit [Fintype H] in
/-- the one-step formula of the count grows with the counts after the move.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hS`: its numbers make sense
* `q`: the probabilities of the robot's actions (implicit)
* `hq`: they are not negative
* `W`, `W'`: two counts for each situation (implicit)
* `h`: the human player
* `ix`, `up`: the situation before the move
* `hW`: after the move the first count is at most the second one

The result is the inequality. -/
theorem stepV_mono (hS : N.Sound) {q : Ar → ℝ} (hq : ∀ a, 0 ≤ q a) {W W' : Sit ι St → ℝ} (h : H)
    (ix : Σ i, St i) (up : Sit ι St) (hW : ∀ y ∈ (N.base.model ix.1).ways h ix.2,
      W ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) ≤ W' ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) :
    N.stepV q W h ix up ≤ N.stepV q W' h ix up := by
  unfold OpenHier.stepV
  refine add_le_add le_rfl (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hW y hy) ?_)
  exact mul_nonneg (Real.rpow_nonneg (volume_nonneg hS _ _ _) _)
    (Real.rpow_nonneg (aimAt_nonneg hS hq h ix y) _)

/-- the power of all grows with the power of each person.

* `H`, `[Fintype H]`, `[Nonempty H]`: the humans, finitely many and at least one (implicit)
* `ξ`: the exponent (implicit)
* `hξ`: it is positive
* `ω`: the weights (implicit)
* `hω`: they are positive
* `I`, `I'`: two powers for each person (implicit)
* `h`: the first one is at most the second one

The result is the inequality. -/
theorem levelP_le_of_le [Nonempty H] {ξ : ℝ} (hξ : 0 < ξ) {ω : H → ℝ} (hω : ∀ h, 0 < ω h)
    {I I' : H → ℝ} (h : ∀ j, I j ≤ I' j) : levelP ξ ω I ≤ levelP ξ ω I' := by
  have p2 : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have h1 : 0 < ∑ j, ω j * (2 : ℝ) ^ (-(ξ * I' j)) :=
    sum_pos (fun j _ => mul_pos (hω j) (p2 _)) univ_nonempty
  have h2 : ∑ j, ω j * (2 : ℝ) ^ (-(ξ * I' j)) ≤ ∑ j, ω j * (2 : ℝ) ^ (-(ξ * I j)) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      one_le_two (neg_le_neg (mul_le_mul_of_nonneg_left (h j) hξ.le))) (hω j).le
  have h3 := Real.logb_le_logb_of_le one_lt_two h1 h2
  unfold levelP
  have h4 : 0 < 1 / ξ := by positivity
  nlinarith

/-- **A model that only lacks something shows too little power.** Let the second hierarchy differ
from the first one only in what people can reach. If its one-step formula never gives more than the
count of the first one, for example because it only lacks waypoints, and if this holds at the edge,
too, then in every situation all its counts are at most those of the first one, and its `V_L` is at
least as great: every person has at most the power that they have in the first one, and so have all
together, now and in the long run.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`: as in `OpenHier`, with finitely many
  humans and at least one (implicit)
* `N`, `N'`, `p`: the two hierarchies and the behaviour of the robot (implicit)
* `h`: they are the same apart from what people can reach
* `hmove`: a move of the robot leads to the same results
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `hp`: the behaviour is a law on the actions
* `hstep`: the one-step formula of the second hierarchy, with the counts of the first one put in,
  gives at most the count of the first one
* `hV`, `hL`: the same at the edge, for the counts and for `V_L`
* `s`: the situation

The result: the inequalities for the counts, for the power of all, for `V_L` and for the long-term
level. -/
theorem steps_below [Nonempty H] (h : SameWorld N N')
    (hmove : ∀ i x a, (N'.base.model i).moveLawOf x a = (N.base.model i).moveLawOf x a)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 < N.par.η) (hp : N.Laws p)
    (hstep : ∀ ix up, N.Moves (ix :: up) → ∀ j,
      N'.stepV (p (ix :: up)) (N.V p j) j ix up ≤ N.V p j (ix :: up))
    (hV : ∀ j s, N'.edgeV j s ≤ N.edgeV j s) (hL : ∀ s, N.edgeVL s ≤ N'.edgeVL s)
    (s : Sit ι St) :
    (∀ j, N'.V p j s ≤ N.V p j s) ∧ N'.P p s ≤ N.P p s ∧ N.VL p s ≤ N'.VL p s ∧
      N'.L p s ≤ N.L p s := by
  have hat : ∀ s, N'.base.atEdge s = N.base.atEdge s := fun s => by
    cases s with
    | nil => rfl
    | cons ix up => exact h.terminal ix.1 ix.2
  have hmv : ∀ s, N'.Moves s ↔ N.Moves s := fun s => by
    unfold OpenHier.Moves
    rw [hat s, h.hand s]
  have hme : ∀ s, N'.base.menuAt s = N.base.menuAt s := fun s => by
    cases s with
    | nil => rfl
    | cons ix up => exact h.menu ix.1 ix.2
  have hp' : N'.Laws p := fun s hs => by
    rw [hme s]
    exact hp s ((hmv s).1 hs)
  have v1' : ∀ j s, 0 < N'.V p j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' hp' j s)
  have hP : ∀ s, (∀ j, N'.V p j s ≤ N.V p j s) → N'.P p s ≤ N.P p s := fun s hs => by
    rw [OpenHier.P_eq, OpenHier.P_eq, h.xi, h.humans, h.zeta]
    refine levelP_le_of_le hξ hS.humans fun j => ?_
    unfold levelI
    exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (v1' j s) (hs j))
      (one_div_nonneg.2 hS.zeta.le)
  have core : (∀ j, N'.V p j s ≤ N.V p j s) ∧ N.VL p s ≤ N'.VL p s := by
    induction hk : N'.base.rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      cases hμ : N.base.hand s with
      | some μ =>
        have hμ' := (h.hand s).trans hμ
        have hl : ∀ s' ∈ μ.support, N'.base.rank s' < k := fun s' hs' =>
          hk ▸ hN'.hand s μ hμ' s' hs'
        refine ⟨fun j => ?_, ?_⟩
        · rw [OpenHier.V_hand hN p j hμ, OpenHier.V_hand hN' p j hμ']
          exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' =>
            (ih _ (hl s' hs') s' rfl).1 j
        · rw [OpenHier.VL_hand hN p hμ, OpenHier.VL_hand hN' p hμ']
          exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => (ih _ (hl s' hs') s' rfl).2
      | none =>
        have hμ' := (h.hand s).trans hμ
        cases he : N.base.atEdge s with
        | true =>
          have he' := (hat s).trans he
          refine ⟨fun j => ?_, ?_⟩
          · rw [OpenHier.V_edge p j hμ he, OpenHier.V_edge p j hμ' he']
            exact hV j s
          · rw [OpenHier.VL_edge p hμ he, OpenHier.VL_edge p hμ' he']
            exact hL s
        | false =>
          cases s with
          | nil => exact absurd he (by simp [Hierarchy.atEdge])
          | cons ix up =>
            have ht : (N.base.model ix.1).terminal ix.2 = false := he
            have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
            have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
            have c1 : ∀ j, N'.V p j (ix :: up) ≤ N.V p j (ix :: up) := fun j => by
              refine le_trans ?_ (hstep ix up hM j)
              rw [OpenHier.V_move hN' p j hμ' ht']
              exact stepV_mono hS' (hp _ hM).1 j ix up fun y hy =>
                (ih _ (hk ▸ hN'.way ix.1 ix.2 up hμ' ht' j y hy) _ rfl).1 j
            refine ⟨c1, ?_⟩
            have c2 := hP _ c1
            rw [OpenHier.VL_move hN p hμ ht, OpenHier.VL_move hN' p hμ' ht', h.eta, h.rate, h.menu]
            refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ ((hp _ hM).1 a)
            rw [hmove]
            refine Meas.expect_mono (hS.move _ _ ht a ha).1 fun m hm => add_le_add ?_ ?_
            · refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
                (OpenHier.stayExp_nonneg hS.rate (hS.dur _ _ ht a ha m hm))
              exact neg_le_neg (mul_le_mul_of_nonneg_left c2 hη.le)
            · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have ha' : a ∈ (N'.base.model ix.1).robotMenu ix.2 := by rw [h.menu]; exact ha
              have hm' : m ∈ ((N'.base.model ix.1).moveLawOf ix.2 a).support := by
                rw [hmove]; exact hm
              exact (ih _ (hk ▸ hN'.act ix.1 ix.2 up hμ' ht' a ha' m hm') _ rfl).2
  refine ⟨core.1, hP s core.1, core.2, ?_⟩
  rw [L_eq, L_eq, h.eta]
  have b1 := mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
    (OpenHier.VL_pos hN hS hp s) core.2) (one_div_nonneg.2 hη.le)
  unfold levelL
  linarith

/-- **A model that only lacks waypoints shows too little power**, by at most
`n log₂ (1/(1 − δ))/ζ` bits with at most `n` moves left, if in each move the missing waypoints make
up at most the share `δ` of the count.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`: as in `OtherWays`, with at least one
  human (implicit)
* `N`, `N'`, `p`, `δ`: the first hierarchy, the model of it, the behaviour and the share (implicit)
* `h`: `OtherWays N N' p δ 0 0`: the two differ only in the waypoints
* `hp0`: the yardstick is the same
* `hw`: so are the volumes
* `hsub`: the second one has only waypoints of the first one
* `heV`, `heL`: the values at the edge are the same
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `hp`: the behaviour is a law on the actions
* `h0`, `h1`: the share is at least 0 and less than 1
* `s`: the situation

The result: each `I_h`, `P` and `L` of the model lie below the right ones, by at most this bound;
`N'.base.rank s` is the number `n`. -/
theorem lacking_fixed [Nonempty H] (h : OtherWays N N' p δ 0 0) (hp0 : N'.par.p₀ = N.par.p₀)
    (hw : ∀ i h y, (N'.base.model i).wayW h y = (N.base.model i).wayW h y)
    (hsub : ∀ i h x, (N'.base.model i).ways h x ⊆ (N.base.model i).ways h x)
    (heV : ∀ j s, N'.edgeV j s = N.edgeV j s) (heL : ∀ s, N'.edgeVL s = N.edgeVL s)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 < N.par.η) (hp : N.Laws p) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Sit ι St) :
    (∀ j, 0 ≤ levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p j s) ∧
        levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p j s) ≤
          N'.base.rank s * (bitsLost δ / N.par.ζ)) ∧
      (0 ≤ N.P p s - N'.P p s ∧ N.P p s - N'.P p s ≤ N'.base.rank s * (bitsLost δ / N.par.ζ)) ∧
        0 ≤ N.L p s - N'.L p s ∧
          N.L p s - N'.L p s ≤ N'.base.rank s * (bitsLost δ / N.par.ζ) := by
  have v1 : ∀ j s, 0 ≤ N.V p j s := fun j s =>
    zero_le_one.trans (OpenHier.one_le_V hN hS hp j s)
  have a1 := otherWays_fixed h hN hN' hS hS' hξ hη hp le_rfl le_rfl h0 h1 s
  rw [mul_zero, add_zero, zero_add] at a1
  have hstep : ∀ ix up, N.Moves (ix :: up) → ∀ j,
      N'.stepV (p (ix :: up)) (N.V p j) j ix up ≤ N.V p j (ix :: up) := fun ix up hM j => by
    rw [V_stepOver hN hM j]
    simp only [OpenHier.stepV, OpenHier.stepOver, h.zeta, h.walk, h.aims, h.menu, hp0, hw]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (hsub _ _ _) fun y _ _ => ?_)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (volume_nonneg hS _ _ _) _)
      (Real.rpow_nonneg (aimAt_nonneg hS (hp _ hM).1 j ix y) _)) (v1 _ _)
  have a2 := steps_below h.toSameWorld h.move hN hN' hS hS' hξ hη hp hstep
    (fun j s => (heV j s).le) (fun s => (heL s).ge) s
  have hp' : N'.Laws p := (h.stepNear hN hS hS' hp le_rfl h0 h1).laws.2 hp
  refine ⟨fun j => ⟨?_, (le_abs_self _).trans (a1.1 j)⟩,
    ⟨sub_nonneg.2 a2.2.1, (le_abs_self _).trans a1.2.1⟩, sub_nonneg.2 a2.2.2.2,
      (le_abs_self _).trans a1.2.2⟩
  rw [sub_nonneg]
  unfold levelI
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
    (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' hp' j s)) (a2.1 j))
      (one_div_nonneg.2 hS.zeta.le)

end Hier

end Rough
end SafeAgents
