import Trial.GoalFree.OrdersBelow
import SafeAgents.GoalFree.Family

/-!
# Metrics that take a mean of an order below 0

`SafeAgents/GoalFree/Between.lean` has for each order `β` between 0 and 1 a metric that takes the
mean of order `β` of the numbers of options `2^X` after a lot that is seen. This file has metrics
for orders below 0. With the laws `W_i` of the plans and the weights `u_y = v_y^(1−ζ) e^(−ζ r d_y)`
of the outcomes,

`2^(β X) = min_p ∑_y u_y^β (∑_i p_i W_i(y)^((1 + (ζ − 1) β) / (1 − β)))^(1 − β)`.

This is the formula of `betweenPower` with the least sum in place of the greatest one: `1/β` is
negative, so that the least sum gives the greatest number of bits.

**Main result.**

* `lowPower_axioms`: for `β < 0`, `ζ ≥ 1`, `1 + (ζ − 1) β > 0` and `r ≥ 0` this metric meets the
  axioms `OptionAxioms` and takes the mean of order `β` after a lot that is seen.

That such a metric takes the mean of no second order, and what a fair lot costs in the place of a
choice, is in `OrderLoss.lean`.

**Others.** If volumes and delays do not matter, no other metric takes a mean of an order below 0
(`MenuAxioms.eq_below`, `AllOrders.lean`). Whether there are others that depend on volumes or delays
is not known here. [open]

Definition: `lowPower`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### A choice -/

/-- the least value of `l^t A + m^t B` over shares `l + m = 1`, for `t > 1`: it is
`(A^s + B^s)^(1/s)` with `s = 1 / (1 − t)`.

* `h1`, `hs`, `hA`, `hB`: `1 < t`; `s = 1 / (1 - t)`; `0 < A`; `0 < B`
* `t`: the exponent of the shares (implicit), with `h1`: greater than 1
* `s`: the number `1 / (1 − t)` (implicit), with `hs`: this equation
* `A`, `B`: the two factors (implicit), with `hA`, `hB`: positive

The result is the bound for all shares, and shares that attain it. -/
theorem share_min {t s A B : ℝ} (h1 : 1 < t) (hs : s = 1 / (1 - t)) (hA : 0 < A) (hB : 0 < B) :
    (∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
      (A ^ s + B ^ s) ^ (1 / s) ≤ l ^ t * A + m ^ t * B) ∧
    (A ^ s / (A ^ s + B ^ s)) ^ t * A + (B ^ s / (A ^ s + B ^ s)) ^ t * B
      = (A ^ s + B ^ s) ^ (1 / s) := by
  have h2 : 1 - t ≠ 0 := (sub_neg.2 h1).ne
  have hs' : 1 / s = 1 - t := by rw [hs, one_div_one_div]
  have st : s * (1 - t) = 1 := by rw [hs, one_div_mul_cancel h2]
  have hAs := Real.rpow_pos_of_pos hA s
  have hBs := Real.rpow_pos_of_pos hB s
  have hD : 0 < A ^ s + B ^ s := add_pos hAs hBs
  obtain ⟨D, eD⟩ : ∃ D, D = A ^ s + B ^ s := ⟨_, rfl⟩
  rw [← eD] at hD ⊢
  have e : ∀ C : ℝ, 0 < C → (C ^ s / D) ^ (1 - t) = C / D ^ (1 - t) := fun C hC => by
    rw [Real.div_rpow (Real.rpow_nonneg hC.le _) hD.le, ← Real.rpow_mul hC.le, st, Real.rpow_one]
  have hDt := Real.rpow_pos_of_pos hD (1 - t)
  rw [hs']
  refine ⟨fun l m hl hm hlm => ?_, ?_⟩
  · have ha : 0 < A ^ s / D := div_pos hAs hD
    have hb : 0 < B ^ s / D := div_pos hBs hD
    have h := (convexOn_rpow h1.le).2 (div_nonneg hl ha.le) (div_nonneg hm hb.le) ha.le hb.le
      (by rw [← add_div, ← eD, div_self hD.ne'])
    simp only [smul_eq_mul] at h
    rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', hlm, Real.one_rpow] at h
    have f : ∀ a l : ℝ, 0 < a → 0 ≤ l → a * (l / a) ^ t = l ^ t * a ^ (1 - t) := fun a l ha hl => by
      rw [Real.div_rpow hl ha.le, Real.rpow_sub ha, Real.rpow_one]
      ring
    rw [f _ _ ha hl, f _ _ hb hm, e A hA, e B hB, mul_div_assoc', mul_div_assoc', ← add_div,
      le_div_iff₀ hDt, one_mul] at h
    exact h
  · have f : ∀ C : ℝ, 0 < C → (C ^ s / D) ^ t * C = C ^ s / D * D ^ (1 - t) := fun C hC => by
      have hc : 0 < C ^ s / D := div_pos (Real.rpow_pos_of_pos hC s) hD
      have g : (C ^ s / D) ^ t * (C ^ s / D) ^ (1 - t) = C ^ s / D := by
        rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
      rw [e C hC] at g
      nth_rewrite 2 [← g]
      field_simp
    rw [f A hA, f B hB, ← add_mul, ← add_div, ← eD, div_self hD.ne', one_mul]

/-- a bound of the sum from below for weights that need not be a law.

* `hα`, `hζ`, `hS`, `hw`: `0 < α`; `0 < ζ`; `S.Ok`; `∀ (i : S.menu.Opt), 0 ≤ w i`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive
* `r`: the discount rate
* `S`: the situation (implicit), with `hS`: its laws hold
* `w`: the weights of the plans (implicit), with `hw`: none is negative

The result is the inequality. -/
theorem leastValue_weights_le {α ζ : ℝ} (hα : 0 < α) (hζ : 0 < ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) {w : S.menu.Opt → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i) ^ (ζ / α) * leastValue α ζ r S ≤ orderSum α ζ r S w := by
  have h0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  rcases h0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (div_pos hζ hα).ne', zero_mul]
    exact orderSum_nonneg hS hw
  · have hp : IsLaw fun i => w i / ∑ i, w i :=
      ⟨fun i => div_nonneg (hw i) h0, by rw [← Finset.sum_div, div_self h.ne']⟩
    have h1 := orderSum_weights (α := α) (ζ := ζ) (r := r) hS hp.1 h0
    simp only [mul_div_cancel₀ _ h.ne'] at h1
    rw [h1]
    exact mul_le_mul_of_nonneg_left (leastValue_le α ζ r hS hp) (Real.rpow_nonneg h0 _)

/-- over a choice between two situations a power of the least sums adds up.

* `hα`, `hζ`, `hS`, `hT`: `0 < α`; `α < ζ`; `S.Ok`; `T.Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`: a positive order, `hζ`: smaller than
  the exponent
* `r`: the discount rate
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws hold

The result is the equation. -/
theorem leastValue_choice {α ζ : ℝ} (hα : 0 < α) (hζ : α < ζ) (r : ℝ) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) :
    leastValue α ζ r (S.choice T) ^ (α / (α - ζ))
      = leastValue α ζ r S ^ (α / (α - ζ)) + leastValue α ζ r T ^ (α / (α - ζ)) := by
  have z0 : 0 < ζ := hα.trans hζ
  have hA := leastValue_pos hα z0.le r hS
  have hB := leastValue_pos hα z0.le r hT
  have hs : α / (α - ζ) = 1 / (1 - ζ / α) := by field_simp
  obtain ⟨hle, heq⟩ := share_min ((one_lt_div hα).2 hζ) hs hA hB
  have s0 : α / (α - ζ) ≠ 0 := div_ne_zero hα.ne' (sub_neg.2 hζ).ne
  have hAs := Real.rpow_pos_of_pos hA (α / (α - ζ))
  have hBs := Real.rpow_pos_of_pos hB (α / (α - ζ))
  have hD := add_pos hAs hBs
  have key : leastValue α ζ r (S.choice T) = (leastValue α ζ r S ^ (α / (α - ζ))
      + leastValue α ζ r T ^ (α / (α - ζ))) ^ (1 / (α / (α - ζ))) := by
    apply le_antisymm
    · obtain ⟨p, hp, ep⟩ := exists_leastValue hα z0.le r hS
      obtain ⟨q, hq, eq⟩ := exists_leastValue hα z0.le r hT
      obtain ⟨l, hl⟩ : ∃ l, l = leastValue α ζ r S ^ (α / (α - ζ))
        / (leastValue α ζ r S ^ (α / (α - ζ)) + leastValue α ζ r T ^ (α / (α - ζ))) := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, m = leastValue α ζ r T ^ (α / (α - ζ))
        / (leastValue α ζ r S ^ (α / (α - ζ)) + leastValue α ζ r T ^ (α / (α - ζ))) := ⟨_, rfl⟩
      have l0 : 0 ≤ l := by rw [hl]; positivity
      have m0 : 0 ≤ m := by rw [hm]; positivity
      have h1 : l + m = 1 := by rw [hl, hm, ← add_div, div_self hD.ne']
      rw [← hl, ← hm] at heq
      rw [← heq]
      have hP : IsLaw (Sum.elim (fun i => l * p i) fun j => m * q j) :=
        ⟨fun k => by
          rcases k with i | j
          · exact mul_nonneg l0 (hp.1 i)
          · exact mul_nonneg m0 (hq.1 j), by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hp.2, hq.2, mul_one, h1]⟩
      refine (leastValue_le α ζ r (S := S.choice T) (hS.choice hT) hP).trans (le_of_eq ?_)
      rw [orderSum_choice hα r S T]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [orderSum_weights hS hp.1 l0, orderSum_weights hT hq.1 m0, ep, eq]
    · refine le_leastValue α ζ r fun (P : S.menu.Opt ⊕ T.menu.Opt → ℝ) hP => ?_
      have h1 : ∑ i, P (Sum.inl i) + ∑ j, P (Sum.inr j) = 1 :=
        (Fintype.sum_sum_type P).symm.trans hP.2
      rw [orderSum_choice hα]
      exact (hle _ _ (Finset.sum_nonneg fun i _ => hP.1 _) (Finset.sum_nonneg fun j _ => hP.1 _)
        h1).trans (add_le_add (leastValue_weights_le hα z0 r hS fun i => hP.1 _)
          (leastValue_weights_le hα z0 r hT fun j => hP.1 _))
  rw [key, ← Real.rpow_mul hD.le, one_div_mul_cancel s0, Real.rpow_one]

/-! ### The metric -/

/-- **The metric of the order `β < 0`**, in bits: `1/β` times `log₂` of the least sum
`∑_y u_y^β (∑_i p_i W_i(y)^((1 + (ζ − 1) β) / (1 − β)))^(1 − β)` over all ways to draw the plan.

* `β`: the order of the mean after a seen lot, meant to lie below 0
* `ζ`, `r`: the exponent of the chances and the rate of time, as in `power ζ r`; meant for
  `ζ ≥ 1` with `1 + (ζ − 1) β > 0` and `r ≥ 0`
* `S`: the situation

The result is the number of bits. -/
noncomputable def lowPower (β ζ r : ℝ) (S : Situation) : ℝ :=
  1 / β * Real.logb 2 (⨅ p : {p : S.menu.Opt → ℝ // IsLaw p}, betweenSum β ζ r S p.1)

variable {β ζ r : ℝ}

/-- **the sum is one of the sums of `OrdersBelow.lean`**, with the exponent `z = 1 + (ζ − 1) β`, the
order `z / (1 − β)` and the rate `ζ r β / z`.

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: a situation (implicit)
* `p`: the chance with which each plan is drawn (implicit)
* `h1`, `hz`, `hS`, `hp`: `β < 1`; `0 < 1 + (ζ - 1) * β`; `S.Ok`; `∀ (i : S.menu.Opt), 0 ≤ p i`
* `β` (implicit), with `h1`: below 1
* `ζ` (implicit), with `hz`: `1 + (ζ − 1) β` is positive
* `r`: the rate of time
* `S` (implicit), with `hS`: a proper situation
* `p` (implicit), with `hp`: chances of the plans that are not negative

The result is the equation. -/
theorem betweenSum_eq_orderSum_low (h1 : β < 1) (hz : 0 < 1 + (ζ - 1) * β) (r : ℝ)
    {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : ∀ i, 0 ≤ p i) :
    betweenSum β ζ r S p = orderSum ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
      (ζ * r * β / (1 + (ζ - 1) * β)) S p := by
  have hb : (0 : ℝ) < 1 - β := sub_pos.2 h1
  refine Finset.sum_congr rfl fun y _ => ?_
  have hA : 0 ≤ ∑ i, p i * S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β)) :=
    meanOrder_sum_nonneg hp fun i => law_nonneg hS y i
  have hv := (hS.vol y).le
  have ht : ζ * r * β / (1 + (ζ - 1) * β) * S.delay y * (1 + (ζ - 1) * β)
      = ζ * r * β * S.delay y := by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hz.ne']
  rw [outWeight, meanOrder, Real.mul_rpow (Real.rpow_nonneg hv _)
      (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.rpow_mul hv,
    ← Real.rpow_mul (Real.exp_pos _).le, Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hA _),
    ← Real.rpow_mul hA, ← Real.exp_mul, ← Real.exp_mul,
    show (1 - ζ) * β = 1 - (1 + (ζ - 1) * β) by ring,
    show 1 / ((1 + (ζ - 1) * β) / (1 - β)) * (1 + (ζ - 1) * β) = 1 - β by field_simp,
    show -(r * S.delay y) * (ζ * β)
      = -(ζ * r * β / (1 + (ζ - 1) * β) * S.delay y) * (1 + (ζ - 1) * β) by
        rw [neg_mul _ (1 + (ζ - 1) * β), ht]
        ring]
  ring

/-- the metric is `1/β` times `log₂` of the least sum of `OrdersBelow.lean`. The arguments are those
of `betweenSum_eq_orderSum_low`.

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: a situation (implicit)
* `h1`, `hz`, `hS`: `β < 1`; `0 < 1 + (ζ - 1) * β`; `S.Ok`
* `β` (implicit), with `h1`: below 1
* `ζ` (implicit), with `hz`: `1 + (ζ − 1) β` is positive
* `r`: the rate of time
* `S` (implicit), with `hS`: a proper situation

The result is the equation. -/
theorem lowPower_eq (h1 : β < 1) (hz : 0 < 1 + (ζ - 1) * β) (r : ℝ) {S : Situation} (hS : S.Ok) :
    lowPower β ζ r S = 1 / β * Real.logb 2 (leastValue ((1 + (ζ - 1) * β) / (1 - β))
      (1 + (ζ - 1) * β) (ζ * r * β / (1 + (ζ - 1) * β)) S) := by
  unfold lowPower leastValue
  exact congrArg (fun x => 1 / β * Real.logb 2 x)
    (iInf_congr fun p => betweenSum_eq_orderSum_low h1 hz r hS p.2.1)

/-- **For each order `β < 0` the metric meets the common axioms, and after a lot that is seen it
takes the mean of order `β` of the numbers of options.**

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `h0`, `hζ`, `hz`, `hr`: `β < 0`; `1 ≤ ζ`; `0 < 1 + (ζ - 1) * β`; `0 ≤ r`
* `β` (implicit), with `h0`: below 0
* `ζ` (implicit), with `hζ`: at least 1, `hz`: `1 + (ζ − 1) β` is positive
* `r` (implicit), with `hr`: at least 0

The result is the conjunction of the lists. -/
theorem lowPower_axioms (h0 : β < 0) (hζ : 1 ≤ ζ) (hz : 0 < 1 + (ζ - 1) * β) (hr : 0 ≤ r) :
    OptionAxioms (lowPower β ζ r) ∧ AxiomSeenLotMean β (lowPower β ζ r) := by
  have h1 : β < 1 := h0.trans one_pos
  have hb : (0 : ℝ) < 1 - β := sub_pos.2 h1
  have z1 : 1 + (ζ - 1) * β ≤ 1 :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hζ) h0.le)
  have a0 : 0 < (1 + (ζ - 1) * β) / (1 - β) := div_pos hz hb
  have hlt : (1 + (ζ - 1) * β) / (1 - β) < 1 + (ζ - 1) * β := by
    rw [div_lt_iff₀ hb]
    nlinarith [mul_neg_of_pos_of_neg hz h0]
  have hr' : ζ * r * β / (1 + (ζ - 1) * β) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (zero_le_one.trans hζ) hr) h0.le) hz.le
  have pos : ∀ {T : Situation}, T.Ok → 0 < leastValue ((1 + (ζ - 1) * β) / (1 - β))
      (1 + (ζ - 1) * β) (ζ * r * β / (1 + (ζ - 1) * β)) T := fun hT => leastValue_pos a0 hz.le _ hT
  have h : AxiomsShared (lowPower β ζ r) :=
    (least_shared a0 (hlt.le.trans z1) hz z1 hr' (one_div_neg.2 h0)).congr
      fun S hS => lowPower_eq h1 hz r hS
  refine ⟨⟨h.unsteered, h.morePlans, fun S Ω _ v d hS hv hd => ?_, h.oneAfterOther,
    fun S T hS hT => ?_⟩, fun C _ γ S hγ hγ1 hS => ?_⟩
  · -- outcomes that no plan can bring about
    have e : ∀ p : S.menu.Opt → ℝ, betweenSum β ζ r (S.idle v d) p = betweenSum β ζ r S p := by
      intro p
      have h := Fintype.sum_sum_type fun y : S.Out ⊕ Ω => outWeight ζ r (S.idle v d) y ^ β
        * (∑ i, p i * (S.idle v d).menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 - β)
      refine h.trans ?_
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset Ω)) fun z _ => ?_, add_zero]
      · rfl
      · have z0 : ∑ i, p i * (S.idle v d).menu.law i (Sum.inr z)
            ^ ((1 + (ζ - 1) * β) / (1 - β)) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            show p i * (0 : ℝ) ^ ((1 + (ζ - 1) * β) / (1 - β)) = 0
            rw [Real.zero_rpow a0.ne', mul_zero]
        rw [z0, Real.zero_rpow hb.ne', mul_zero]
    exact congrArg (fun x => 1 / β * Real.logb 2 x) (iInf_congr fun p => e p.1)
  · have key : ∀ {T : Situation} (hT : T.Ok), (2 : ℝ) ^ lowPower β ζ r T
        = leastValue ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
          (ζ * r * β / (1 + (ζ - 1) * β)) T ^ (1 / β) := fun hT => by
      rw [lowPower_eq h1 hz r hT, mul_comm, Real.rpow_mul zero_le_two,
        Real.rpow_logb two_pos (by norm_num) (pos hT)]
    have he : (1 + (ζ - 1) * β) / (1 - β)
        / ((1 + (ζ - 1) * β) / (1 - β) - (1 + (ζ - 1) * β)) = 1 / β := by
      have : (1 + (ζ - 1) * β) / (1 - β) - (1 + (ζ - 1) * β)
          = (1 + (ζ - 1) * β) * β / (1 - β) := by
        field_simp
        ring
      rw [this]
      have := h0.ne
      field_simp
    rw [key (hS.choice hT), key hS, key hT, ← he]
    exact leastValue_choice a0 hlt _ hS hT
  · have key : ∀ {T : Situation} (hT : T.Ok), (2 : ℝ) ^ (β * lowPower β ζ r T)
        = leastValue ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
          (ζ * r * β / (1 + (ζ - 1) * β)) T := fun hT => by
      rw [lowPower_eq h1 hz r hT, ← mul_assoc, mul_one_div_cancel h0.ne, one_mul,
        Real.rpow_logb two_pos (by norm_num) (pos hT)]
    rw [key (ok_lot hγ hγ1 hS), leastValue_lot a0 hz.le _ hγ hγ1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [key (hS c)]

end GoalFree

end SafeAgents
