import Trial.GoalFree.LowPower

/-!
# Means of any order: which order, and what a lot costs (trial, for review)

`AxiomSeenLotMean β` says that after a lot that is seen the number of options `2^X` is the mean of
order `β` of the numbers that the lot may bring. `MeanOrder.lean` shows that a metric takes the mean
of at most one order `β > 0`. This file adds the orders below 0, and asks what it costs if a fair
lot takes the place of a choice. For metrics with the shared axioms on which options add up:

* `order_unique_ne`: a metric takes the mean of at most one order `β ≠ 0`; two metrics that take the
  means of different orders do not have the scale of `AxiomSeenLot` in common (`mean_scale_unique`).
* `not_lotLoss_of_mean`: if the order is neither 0 nor 1, a fair lot in the place of a choice does
  not always cost the same. So `AxiomLotForChoice` fails, too (`not_lotForChoice_of_mean`).

Both come from one example, a fair lot between one sure outcome and a free choice between two: the
mean of order `β` of the numbers 1 and 2.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X Y : Situation → ℝ} {β β' : ℝ}

/-! ### The mean of the numbers 1 and 2 -/

/-- the mean of order `−β` of the numbers 1 and 2 is 2 divided by their mean of order `β`: in bits
it is `1 − x` in place of `x`.

* `hx`: `2 ^ (β * x) = (2 ^ β + 1) / 2`
* `β`: the order (implicit)
* `x`: the mean of order `β`, in bits (implicit), with `hx`: the equation for it

The result is the equation for `1 − x` and the order `−β`. -/
theorem fairMean_neg {x : ℝ} (hx : (2 : ℝ) ^ (β * x) = (2 ^ β + 1) / 2) :
    (2 : ℝ) ^ (-β * (1 - x)) = (2 ^ (-β) + 1) / 2 := by
  have h : (2 : ℝ) ^ (-β) * 2 ^ β = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  rw [show -β * (1 - x) = -β + β * x by ring, Real.rpow_add two_pos, hx]
  linear_combination h / 2

/-- the mean of an order above 0 of the numbers 1 and 2 is more than half a bit.

* `h0`, `hx`: `0 < β`; `2 ^ (β * x) = (2 ^ β + 1) / 2`
* `β`: the order (implicit), with `h0`: positive
* `x`: the mean, in bits (implicit), with `hx`: the equation for it

The result is the inequality. -/
theorem half_lt_fairMean (h0 : 0 < β) {x : ℝ} (hx : (2 : ℝ) ^ (β * x) = (2 ^ β + 1) / 2) :
    1 / 2 < x := by
  have h := fairMean_bits_lt h0.ne'
  rw [← hx, Real.rpow_lt_rpow_left_iff one_lt_two] at h
  exact lt_of_mul_lt_mul_left h h0.le

/-- the mean of an order below 0 of the numbers 1 and 2 is less than half a bit.

* `h0`, `hx`: `β < 0`; `2 ^ (β * x) = (2 ^ β + 1) / 2`
* `β`: the order (implicit), with `h0`: negative
* `x`: the mean, in bits (implicit), with `hx`: the equation for it

The result is the inequality. -/
theorem fairMean_lt_half (h0 : β < 0) {x : ℝ} (hx : (2 : ℝ) ^ (β * x) = (2 ^ β + 1) / 2) :
    x < 1 / 2 := by
  linarith [half_lt_fairMean (neg_pos.2 h0) (fairMean_neg hx)]

/-- the means of two different orders of the numbers 1 and 2 are different.

* `h0`, `h0'`, `hx`, `hx'`: `β ≠ 0`; `β' ≠ 0`; `2 ^ (β * x) = (2 ^ β + 1) / 2`; `2 ^ (β' * x) = (2 ^
  β' + 1) / 2`
* `β`, `β'`: the orders (implicit), with `h0`, `h0'`: not 0
* `x`: a number that is both means, in bits (implicit), with `hx`, `hx'`: the two equations

The result is the equation of the orders. -/
theorem fairMean_order (h0 : β ≠ 0) (h0' : β' ≠ 0) {x : ℝ}
    (hx : (2 : ℝ) ^ (β * x) = (2 ^ β + 1) / 2) (hx' : (2 : ℝ) ^ (β' * x) = (2 ^ β' + 1) / 2) :
    β = β' := by
  have pos : ∀ a b y : ℝ, 0 < a → 0 < b → (2 : ℝ) ^ (a * y) = (2 ^ a + 1) / 2 →
      (2 : ℝ) ^ (b * y) = (2 ^ b + 1) / 2 → a = b := fun a b y ha hb h h' => by
    rcases lt_trichotomy a b with l | l | l
    · exact absurd h' (fairMean_lt ha l h).ne
    · exact l
    · exact absurd h (fairMean_lt hb l h').ne
  rcases h0.lt_or_gt with l | l <;> rcases h0'.lt_or_gt with l' | l'
  · exact neg_injective
      (pos _ _ _ (neg_pos.2 l) (neg_pos.2 l') (fairMean_neg hx) (fairMean_neg hx'))
  · exact absurd (fairMean_lt_half l hx) (half_lt_fairMean l' hx').not_gt
  · exact absurd (fairMean_lt_half l' hx') (half_lt_fairMean l hx).not_gt
  · exact pos _ _ _ l l' hx hx'

/-- the mean of order `β` of the numbers 1 and 2 is `3/2` only for `β = 1`.

* `h0`, `h1`, `hx`: `β ≠ 0`; `β ≠ 1`; `2 ^ (β * x) = (2 ^ β + 1) / 2`
* `β`: the order (implicit), with `h0`, `h1`: neither 0 nor 1
* `x`: the mean, in bits (implicit), with `hx`: the equation for it

The result is the inequality. -/
theorem fairMean_ne (h0 : β ≠ 0) (h1 : β ≠ 1) {x : ℝ}
    (hx : (2 : ℝ) ^ (β * x) = (2 ^ β + 1) / 2) : (2 : ℝ) ^ x ≠ 3 / 2 := fun h =>
  h1 (fairMean_order h0 one_ne_zero hx (by rw [one_mul, h, Real.rpow_one]; norm_num))

/-! ### One order for each metric -/

/-- a metric that takes the mean of an order below 0 has a scale for lots that are seen: `−2^(β x)`.

* `h0`, `hm`: `β < 0`; `GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit)
* `β`: the order (implicit), with `h0`: negative, `hm`: the metric takes this mean

The result is the axiom. -/
theorem seenLot_of_mean_neg (h0 : β < 0) (hm : AxiomSeenLotMean β X) : AxiomSeenLot X :=
  ⟨fun x => -2 ^ (β * x), fun _ _ h => neg_lt_neg (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (mul_lt_mul_of_neg_left h h0)), fun C _ γ S hγ hγ1 hS => by
      simp only [hm C γ S hγ hγ1 hS, mul_neg, Finset.sum_neg_distrib]⟩

/-- **a metric takes the mean of at most one order other than 0** after a lot that is seen, if
options add up.

* `hX`, `ho`, `h0`, `h0'`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`; `β ≠ 0`; `β' ≠
  0`
* `h`, `h'`: `GoalFree.AxiomSeenLotMean β X`; `GoalFree.AxiomSeenLotMean β' X`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up
* `β`, `β'`: the orders (implicit), with `h0`, `h0'`: not 0, `h`, `h'`: the metric takes both means

The result is the equation. -/
theorem order_unique_ne (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) (h0 : β ≠ 0) (h0' : β' ≠ 0)
    (h : AxiomSeenLotMean β X) (h' : AxiomSeenLotMean β' X) : β = β' :=
  fairMean_order h0 h0' (fairLot_mean hX ho h) (fairLot_mean hX ho h')

/-- two metrics with one scale for lots that are seen give the fair lot between a sure outcome and a
free choice between two the same value.

* `hX`, `hY`, `ox`, `oy`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomsShared Y`;
  `GoalFree.AxiomOptionsAdd X`; `GoalFree.AxiomOptionsAdd Y`
* `hφ`: `StrictMono φ`
* `hx`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Situation), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (X (GoalFree.lot γ S)) = ∑ c, γ c * φ (X (S c))`
* `hy`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Situation), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (Y (GoalFree.lot γ S)) = ∑ c, γ c * φ (Y (S c))`
* `X`, `Y`: the metrics (implicit), with `hX`, `hY`: the shared axioms, `ox`, `oy`: options add up
* `φ`: the scale (implicit), with `hφ`: strictly increasing, `hx`, `hy`: on it both metrics take
  the mean over a lot that is seen

The result is the equation. -/
theorem fairLot_scale (hX : AxiomsShared X) (hY : AxiomsShared Y) (ox : AxiomOptionsAdd X)
    (oy : AxiomOptionsAdd Y) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hx : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → φ (X (lot γ S)) = ∑ c, γ c * φ (X (S c)))
    (hy : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → φ (Y (lot γ S)) = ∑ c, γ c * φ (Y (S c))) :
    X (lot (fun _ : Bool => 1 / 2) fun b => cond b (freeChoice Bool) (sure 1 0))
      = Y (lot (fun _ : Bool => 1 / 2) fun b => cond b (freeChoice Bool) (sure 1 0)) := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  refine hφ.injective ?_
  rw [hx Bool _ _ (fun _ => one_half_pos) (by rw [Fintype.sum_bool]; norm_num)
    (ok_cond (ok_freeChoice Bool) o1), hy Bool _ _ (fun _ => one_half_pos)
    (by rw [Fintype.sum_bool]; norm_num) (ok_cond (ok_freeChoice Bool) o1), Fintype.sum_bool,
    Fintype.sum_bool]
  show 1 / 2 * φ (X (freeChoice Bool)) + 1 / 2 * φ (X (sure 1 0))
    = 1 / 2 * φ (Y (freeChoice Bool)) + 1 / 2 * φ (Y (sure 1 0))
  rw [freeChoice_bool hX ox, freeChoice_bool hY oy, sureWorld_of hX, sureWorld_of hY]

/-- **two metrics that take the means of different orders do not have a scale in common.**

* `hX`, `hY`, `ox`, `oy`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomsShared Y`;
  `GoalFree.AxiomOptionsAdd X`; `GoalFree.AxiomOptionsAdd Y`
* `h0`, `h0'`, `h`, `h'`: `β ≠ 0`; `β' ≠ 0`; `GoalFree.AxiomSeenLotMean β X`;
  `GoalFree.AxiomSeenLotMean β' Y`
* `hφ`: `StrictMono φ`
* `hx`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Situation), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (X (GoalFree.lot γ S)) = ∑ c, γ c * φ (X (S c))`
* `hy`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Situation), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (Y (GoalFree.lot γ S)) = ∑ c, γ c * φ (Y (S c))`
* `X`, `Y`: the metrics (implicit), with `hX`, `hY`: the shared axioms, `ox`, `oy`: options add up
* `β`, `β'`: the orders (implicit), with `h0`, `h0'`: not 0, `h`, `h'`: the metrics take these means
* `φ`: the scale (implicit), with `hφ`: strictly increasing, `hx`, `hy`: on it both metrics take
  the mean over a lot that is seen

The result is the equation of the orders. -/
theorem mean_scale_unique (hX : AxiomsShared X) (hY : AxiomsShared Y) (ox : AxiomOptionsAdd X)
    (oy : AxiomOptionsAdd Y) (h0 : β ≠ 0) (h0' : β' ≠ 0) (h : AxiomSeenLotMean β X)
    (h' : AxiomSeenLotMean β' Y) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hx : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → φ (X (lot γ S)) = ∑ c, γ c * φ (X (S c)))
    (hy : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → φ (Y (lot γ S)) = ∑ c, γ c * φ (Y (S c))) : β = β' := by
  have e := fairLot_mean hX ox h
  rw [fairLot_scale hX hY ox oy hφ hx hy] at e
  exact fairMean_order h0 h0' e (fairLot_mean hY oy h')

/-! ### What a lot costs in the place of a choice -/

/-- the value of a fair lot in the place of a choice.

* `hX`, `hm`, `hS`, `hT`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomSeenLotMean β X`; `S.Ok`; `T.Ok`
* `X`: the metric (implicit), with `hX`: the shared axioms
* `β`: the order (implicit), with `hm`: the metric takes this mean after a lot that is seen
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws

The result is the equation, in the power of 2 to `β` times the value. -/
theorem coin_mean (hX : AxiomsShared X) (hm : AxiomSeenLotMean β X) {S T : Situation} (hS : S.Ok)
    (hT : T.Ok) : (2 : ℝ) ^ (β * X (S.coin T))
      = 2 ^ (β * X (sure 2 0)) * ((2 ^ (β * X S) + 2 ^ (β * X T)) / 2) := by
  have h2 : (sure 2 0).Ok := ok_sure two_pos le_rfl
  have e : ∀ U : Situation, U.Ok →
      (2 : ℝ) ^ (β * X (U.andThen (sure 2 0))) = 2 ^ (β * X (sure 2 0)) * 2 ^ (β * X U) :=
    fun U hU => by rw [hX.oneAfterOther U _ hU h2, mul_add, add_comm, Real.rpow_add two_pos]
  rw [coin_eq_lot hX hS hT, hm Bool _ _ (fun _ => one_half_pos)
    (by rw [Fintype.sum_bool]; norm_num) fun b => (ok_cond hS hT b).andThen h2, Fintype.sum_bool]
  show 1 / 2 * (2 : ℝ) ^ (β * X (S.andThen (sure 2 0)))
    + 1 / 2 * 2 ^ (β * X (T.andThen (sure 2 0))) = _
  rw [e S hS, e T hT]
  ring

/-- **if a metric takes the mean of an order other than 0 and 1, a fair lot in the place of a choice
does not always cost the same.**

* `hX`, `ho`, `hm`, `h0`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`;
  `GoalFree.AxiomSeenLotMean β X`; `β ≠ 0`
* `h1`: `β ≠ 1`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up
* `β`: the order (implicit), with `h0`, `h1`: neither 0 nor 1, `hm`: the metric takes this mean

The result is the negation of the axiom that leaves the loss open. -/
theorem not_lotLoss_of_mean (hX : AxiomsShared X) (ho : AxiomOptionsAdd X)
    (hm : AxiomSeenLotMean β X) (h0 : β ≠ 0) (h1 : β ≠ 1) : ¬ AxiomLotLoss X := by
  rintro ⟨c, -, hl⟩
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have o2 := ok_freeChoice Bool
  have s := sureWorld_of hX
  have f := freeChoice_bool hX ho
  have a1 := ho _ _ o1 o1
  have a2 := ho _ _ o2 o1
  rw [s, Real.rpow_zero] at a1
  rw [s, f, Real.rpow_zero, Real.rpow_one] at a2
  have b1 := coin_mean hX hm o1 o1
  have b2 := coin_mean hX hm o2 o1
  rw [s, mul_zero, Real.rpow_zero, hl _ _ o1 o1] at b1
  rw [s, f, mul_zero, Real.rpow_zero, mul_one, hl _ _ o2 o1] at b2
  -- the choice between two sure outcomes is one bit, so the volume 2 costs what the lot costs
  have c1 : X ((sure 1 0).choice (sure 1 0)) = 1 := by
    have h := congrArg (Real.logb 2) a1
    rwa [one_add_one_eq_two, Real.logb_rpow two_pos (by norm_num),
      Real.logb_self_eq_one one_lt_two] at h
  have u : X (sure 2 0) = 1 - c := by
    rw [c1, one_add_one_eq_two, div_self two_ne_zero, mul_one] at b1
    have h := congrArg (Real.logb 2) b1
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at h
    exact (mul_left_cancel₀ h0 h).symm
  refine fairMean_ne h0 h1 (x := X ((freeChoice Bool).choice (sure 1 0)) - 1) ?_ ?_
  · have p : (0 : ℝ) < 2 ^ (β * (1 - c)) := Real.rpow_pos_of_pos two_pos _
    refine mul_left_cancel₀ p.ne' ?_
    rw [← Real.rpow_add two_pos, ← u, ← b2, u]
    congr 1
    ring
  · rw [Real.rpow_sub two_pos, a2, Real.rpow_one]
    norm_num

/-- **so a fair lot in the place of a choice does not always cost one bit.**

* `hX`, `ho`, `hm`, `h0`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`;
  `GoalFree.AxiomSeenLotMean β X`; `β ≠ 0`
* `h1`: `β ≠ 1`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up
* `β`: the order (implicit), with `h0`, `h1`: neither 0 nor 1, `hm`: the metric takes this mean

The result is the negation of the axiom. -/
theorem not_lotForChoice_of_mean (hX : AxiomsShared X) (ho : AxiomOptionsAdd X)
    (hm : AxiomSeenLotMean β X) (h0 : β ≠ 0) (h1 : β ≠ 1) : ¬ AxiomLotForChoice X := fun h =>
  not_lotLoss_of_mean hX ho hm h0 h1 ⟨1, one_pos, h⟩

end GoalFree

end SafeAgents
