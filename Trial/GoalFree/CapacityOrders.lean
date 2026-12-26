import Trial.GoalFree.OrderLoss

/-!
# The capacities of the orders `α` of information theory (trial, for review)

Klyubin's empowerment is the capacity of the menu of plans: the greatest mutual information between
plan and outcome. Information theory has a capacity `C_α` for each order `α > 0`, with `C_1` this
one. For `α ≠ 1`, in the form of Sibson, it is the greatest value over all laws `p` on the plans of

`I_α(p) = α/(α − 1) log₂ ∑_y (∑_i p_i W_i(y)^α)^(1/α)` (`orderInfo α`).

**What it has to do with the metrics here.** For orders above 1 it is the metric `betweenPower β 1
0` that takes the mean of order `β = 1 − 1/α` after a lot that is seen
(`betweenPower_eq_orderCapacity`); for orders below 1 it is `lowPower β 1 0`, with the same `β`,
which is then below 0 (`lowPower_eq_orderCapacity`).

**Main results**, for each order `0 < α < ∞`:

* `orderCapacity_shared`: the capacity meets the four axioms that individual power and Klyubin's
  empowerment share, and options add up (`orderCapacity_options`);
* `orderCapacity_scale_unique`: it has a scale of its own for lots that are seen, and capacities of
  different orders do not have one in common;
* `not_lotForChoice_orderCapacity`: a fair lot in the place of a choice does not always cost one
  bit, and not even always the same (`not_lotLoss_orderCapacity`).

**Status**: proved with the standard axioms only; no `sorry`. Definitions for review: `orderInfo`,
`orderCapacity`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω : Type} [Fintype Ω]

/-! ### The definitions -/

/-- **The information of order `α`** between plan and outcome in bits, in the form of Sibson:
`α/(α − 1) log₂ ∑_y (∑_i p_i W_i(y)^α)^(1/α)`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `α`: the order, meant to be positive and not 1
* `M`: the menu; `W_i(y)` is the chance of the outcome `y` under the plan `i`
* `p`: the chance with which each plan is drawn

The result is a real. -/
noncomputable def orderInfo (α : ℝ) (M : Menu Ω) (p : M.Opt → ℝ) : ℝ :=
  α / (α - 1) * Real.logb 2 (∑ y, (∑ i, p i * M.law i y ^ α) ^ (1 / α))

open Classical in
/-- **The capacity of order `α`** of a menu in bits: the greatest information of this order over all
ways to draw the plan. The order 1 is Klyubin's empowerment, with the mutual information.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `α`: the order, meant to be positive
* `M`: the menu

The result is a real. -/
noncomputable def orderCapacity (α : ℝ) (M : Menu Ω) : ℝ :=
  if α = 1 then klyubinEmpowerment M else ⨆ p : {p : M.Opt → ℝ // IsLaw p}, orderInfo α M p.1

/-- the capacity of order 1 is Klyubin's empowerment.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu

The result is the equation. -/
theorem orderCapacity_one (M : Menu Ω) : orderCapacity 1 M = klyubinEmpowerment M := ite_eq_left rfl

/-! ### The capacities are metrics of the family -/

/-- a function takes its greatest value where the values are greatest.

* `h`: `∀ (y : P), f y ≤ f x`
* `P`: the arguments (implicit)
* `f`: the function (implicit)
* `x`: the argument (implicit), with `h`: no value is greater than the one at `x`

The result is the equation. -/
theorem iSup_eq_at {P : Type} {f : P → ℝ} {x : P} (h : ∀ y, f y ≤ f x) : ⨆ y, f y = f x :=
  have : Nonempty P := ⟨x⟩
  le_antisymm (ciSup_le h) (le_ciSup (f := f) ⟨f x, by rintro _ ⟨y, rfl⟩; exact h y⟩ x)

/-- the sum in the information of order `α` is one of the sums of `Orders.lean`.

* `α`: the order
* `S`: the situation
* `p`: the chances of the plans

The result is the equation. -/
theorem orderInfo_eq (α : ℝ) (S : Situation) (p : S.menu.Opt → ℝ) :
    orderInfo α S.menu p = α / (α - 1) * Real.logb 2 (orderSum α 1 0 S p) := by
  simp only [orderInfo, orderSum, meanOrder, sub_self, Real.rpow_zero, zero_mul, neg_zero,
    Real.exp_zero, one_mul, Real.rpow_one]

/-- **an order above 1**: the capacity is `α/(α − 1) log₂` of the greatest sum.

* `h`, `hS`: `1 < α`; `S.Ok`
* `α`: the order (implicit), with `h`: above 1
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the equation. -/
theorem orderCapacity_above {α : ℝ} (h : 1 < α) {S : Situation} (hS : S.Ok) :
    orderCapacity α S.menu = α / (α - 1) * Real.logb 2 (orderValue α 1 0 S) := by
  have h0 := one_pos.trans h
  obtain ⟨p, hp, e⟩ := exists_orderValue h0 zero_le_one 0 S
  rw [orderCapacity, ite_eq_right h.ne', e, ← orderInfo_eq]
  refine iSup_eq_at (x := (⟨p, hp⟩ : {p : S.menu.Opt → ℝ // IsLaw p})) fun q => ?_
  rw [orderInfo_eq, orderInfo_eq, ← e]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (orderSum_pos hS q.2)
    (orderSum_le h0 zero_le_one 0 q.2)) (div_pos h0 (sub_pos.2 h)).le

/-- **an order below 1**: the capacity is `α/(α − 1) log₂` of the least sum; the factor is negative.

* `h0`, `h`, `hS`: `0 < α`; `α < 1`; `S.Ok`
* `α`: the order (implicit), with `h0`, `h`: between 0 and 1
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the equation. -/
theorem orderCapacity_below {α : ℝ} (h0 : 0 < α) (h : α < 1) {S : Situation} (hS : S.Ok) :
    orderCapacity α S.menu = α / (α - 1) * Real.logb 2 (leastValue α 1 0 S) := by
  obtain ⟨p, hp, e⟩ := exists_leastValue h0 zero_le_one 0 hS
  rw [orderCapacity, ite_eq_right h.ne, e, ← orderInfo_eq]
  refine iSup_eq_at (x := (⟨p, hp⟩ : {p : S.menu.Opt → ℝ // IsLaw p})) fun q => ?_
  rw [orderInfo_eq, orderInfo_eq, ← e]
  exact mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two
    (leastValue_pos h0 zero_le_one 0 hS) (leastValue_le α 1 0 hS q.2))
    (div_neg_of_pos_of_neg h0 (sub_neg.2 h)).le

/-- **for `ζ = 1` and `r = 0` the metric of order `β` between Klyubin's empowerment and individual
power is the capacity of order `1/(1 − β)`.**

* `h0`, `h1`, `hS`: `0 < β`; `β < 1`; `S.Ok`
* `β`: the order of the mean (implicit), with `h0`, `h1`: between 0 and 1
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the equation. -/
theorem betweenPower_eq_orderCapacity {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {S : Situation}
    (hS : S.Ok) : betweenPower β 1 0 S = orderCapacity (1 / (1 - β)) S.menu := by
  have hb : 0 < 1 - β := sub_pos.2 h1
  have ha : 1 < 1 / (1 - β) := by rw [one_lt_div hb]; linarith
  have e : 1 / (1 - β) / (1 / (1 - β) - 1) = 1 / β := by
    have : 1 / (1 - β) - 1 = β / (1 - β) := by
      field_simp
      ring
    rw [this]
    field_simp
  rw [orderCapacity_above ha hS, e, betweenPower, betweenValue_eq_orderValue h0 h1 le_rfl 0 hS]
  simp only [sub_self, zero_mul, add_zero, mul_zero, zero_div]

/-- **for orders below 0** it is the metric of `LowPower.lean`.

* `h0`, `hS`: `β < 0`; `S.Ok`
* `β`: the order of the mean (implicit), with `h0`: below 0
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the equation. -/
theorem lowPower_eq_orderCapacity {β : ℝ} (h0 : β < 0) {S : Situation} (hS : S.Ok) :
    lowPower β 1 0 S = orderCapacity (1 / (1 - β)) S.menu := by
  have hb : 0 < 1 - β := sub_pos.2 (h0.trans one_pos)
  have ha : 1 / (1 - β) < 1 := by rw [div_lt_one hb]; linarith
  have e : 1 / (1 - β) / (1 / (1 - β) - 1) = 1 / β := by
    have : 1 / (1 - β) - 1 = β / (1 - β) := by
      field_simp
      ring
    rw [this]
    have := h0.ne
    field_simp
  rw [orderCapacity_below (one_div_pos.2 hb) ha hS, e,
    lowPower_eq (h0.trans one_pos) (by rw [sub_self, zero_mul, add_zero]; exact one_pos) 0 hS]
  simp only [sub_self, zero_mul, add_zero, mul_zero, zero_div]

/-! ### The axioms -/

variable {α α' : ℝ}

/-- **the capacity of an order other than 1 meets the common axioms, and after a lot that is seen it
takes the mean of order `1 − 1/α` of the numbers of options.**

* `h0`, `h1`: `0 < α`; `α ≠ 1`
* `α`: the order (implicit), with `h0`, `h1`: positive and not 1

The result is the conjunction of the lists. -/
theorem orderCapacity_axioms (h0 : 0 < α) (h1 : α ≠ 1) :
    OptionAxioms (fun S => orderCapacity α S.menu) ∧
      AxiomSeenLotMean (1 - 1 / α) fun S => orderCapacity α S.menu := by
  have e : 1 / (1 - (1 - 1 / α)) = α := by rw [sub_sub_cancel, one_div_one_div]
  have transfer : ∀ {Y : Situation → ℝ}, OptionAxioms Y ∧ AxiomSeenLotMean (1 - 1 / α) Y →
      (∀ S : Situation, S.Ok → Y S = orderCapacity α S.menu) →
      OptionAxioms (fun S => orderCapacity α S.menu) ∧
        AxiomSeenLotMean (1 - 1 / α) fun S => orderCapacity α S.menu := fun hY h =>
    ⟨hY.1.congr fun S hS => (h S hS).symm, fun C _ γ S hγ hγ1 hS => by
      show (2 : ℝ) ^ ((1 - 1 / α) * orderCapacity α (lot γ S).menu)
        = ∑ c, γ c * 2 ^ ((1 - 1 / α) * orderCapacity α (S c).menu)
      rw [← h _ (ok_lot hγ hγ1 hS), hY.2 C γ S hγ hγ1 hS]
      exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]⟩
  rcases h1.lt_or_gt with h | h
  · have b0 : 1 - 1 / α < 0 := sub_neg.2 ((one_lt_div h0).2 h)
    exact transfer (lowPower_axioms b0 le_rfl (by rw [sub_self, zero_mul, add_zero]; exact one_pos)
      le_rfl) fun S hS => by rw [lowPower_eq_orderCapacity b0 hS, e]
  · have b0 : 0 < 1 - 1 / α := sub_pos.2 ((div_lt_one h0).2 h)
    have b1 : 1 - 1 / α < 1 := sub_lt_self _ (one_div_pos.2 h0)
    exact transfer (betweenPower_axioms b0 b1 le_rfl le_rfl) fun S hS => by
      rw [betweenPower_eq_orderCapacity b0 b1 hS, e]

/-- the capacity of each order `0 < α < ∞` meets the common axioms; options add up.

* `h0`: `0 < α`
* `α`: the order (implicit), with `h0`: positive

The result is the list `OptionAxioms`. -/
theorem orderCapacity_options (h0 : 0 < α) : OptionAxioms fun S => orderCapacity α S.menu := by
  by_cases h1 : α = 1
  · subst h1
    exact (optionAxioms_regKlyubin le_rfl le_rfl).congr fun S _ =>
      (orderCapacity_one S.menu).trans (regKlyubin_one S).symm
  · exact (orderCapacity_axioms h0 h1).1

/-- **the capacity of each order `0 < α < ∞` meets the four axioms that individual power and
Klyubin's empowerment share.**

* `h0`: `0 < α`
* `α`: the order (implicit), with `h0`: positive

The result is the list of the four axioms. -/
theorem orderCapacity_shared (h0 : 0 < α) : AxiomsShared fun S => orderCapacity α S.menu := by
  refine (orderCapacity_options h0).shared ?_
  by_cases h1 : α = 1
  · subst h1
    simp only [orderCapacity_one]
    exact klyubin_shared.seenLot
  · have hm := (orderCapacity_axioms h0 h1).2
    rcases lt_or_gt_of_ne h1 with h | h
    · exact seenLot_of_mean_neg (sub_neg.2 ((one_lt_div h0).2 h)) hm
    · exact seenLot_of_mean (sub_pos.2 ((div_lt_one h0).2 h)) hm

/-- the capacity of a fair lot between one sure outcome and a free choice between two: half a bit
for the order 1, and for any other order the mean of order `1 − 1/α` of the numbers 1 and 2.

* `h0`: `0 < α`
* `α`: the order (implicit), with `h0`: positive

The result is one of the two equations. -/
theorem orderCapacity_fairLot (h0 : 0 < α) : ∃ x, orderCapacity α (lot (fun _ : Bool => 1 / 2)
    fun b => cond b (freeChoice Bool) (sure 1 0)).menu = x ∧ (α = 1 ∧ x = 1 / 2 ∨
      1 - 1 / α ≠ 0 ∧ (2 : ℝ) ^ ((1 - 1 / α) * x) = (2 ^ (1 - 1 / α) + 1) / 2) := by
  have hs := orderCapacity_shared h0
  have ho := (orderCapacity_options h0).optionsAdd
  by_cases h1 : α = 1
  · have hb : AxiomSeenLotBits fun S => orderCapacity α S.menu := by
      simp only [h1, orderCapacity_one]
      exact klyubin_seenLotBits
    exact ⟨_, rfl, Or.inl ⟨h1, fairLot_bits (X := fun S => orderCapacity α S.menu) hs ho hb⟩⟩
  · have hm := fairLot_mean (X := fun S => orderCapacity α S.menu) hs ho
      (orderCapacity_axioms h0 h1).2
    refine ⟨_, rfl, Or.inr ⟨fun h => h1 ?_, hm⟩⟩
    have := sub_eq_zero.1 h
    rw [eq_div_iff h0.ne', one_mul] at this
    exact this

/-- the number of `orderCapacity_fairLot` tells the order.

* `h`: `α = 1 ∧ x = 1 / 2 ∨ 1 - 1 / α ≠ 0 ∧ 2 ^ ((1 - 1 / α) * x) = (2 ^ (1 - 1 / α) + 1) / 2`
* `h'`: `α' = 1 ∧ x = 1 / 2 ∨ 1 - 1 / α' ≠ 0 ∧ 2 ^ ((1 - 1 / α') * x) = (2 ^ (1 - 1 / α') + 1) / 2`
* `α`, `α'`: the orders (implicit), with `h`, `h'`: the number `x` belongs to both
* `x`: the number (implicit)

The result is the equation of the orders. -/
theorem fairNumber_order {x : ℝ} (h : α = 1 ∧ x = 1 / 2 ∨
      1 - 1 / α ≠ 0 ∧ (2 : ℝ) ^ ((1 - 1 / α) * x) = (2 ^ (1 - 1 / α) + 1) / 2)
    (h' : α' = 1 ∧ x = 1 / 2 ∨
      1 - 1 / α' ≠ 0 ∧ (2 : ℝ) ^ ((1 - 1 / α') * x) = (2 ^ (1 - 1 / α') + 1) / 2) : α = α' := by
  rcases h with ⟨h, hx⟩ | ⟨h, hx⟩ <;> rcases h' with ⟨h', hx'⟩ | ⟨h', hx'⟩
  · rw [h, h']
  · rw [hx] at hx'
    exact absurd hx' (fairMean_bits_lt h').ne
  · rw [hx'] at hx
    exact absurd hx (fairMean_bits_lt h).ne
  · have g : 1 / α = 1 / α' := by linarith [fairMean_order h h' hx hx']
    rw [one_div, one_div] at g
    exact inv_injective g

/-- **the capacities of two different orders do not have a scale for lots in common.**

* `h0`, `h0'`, `hφ`: `0 < α`; `0 < α'`; `StrictMono φ`
* `h`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Situation), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (GoalFree.orderCapacity α (GoalFree.lot γ S).menu) =
  ∑ c, γ c * φ (GoalFree.orderCapacity α (S c).menu)`
* `h'`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Situation), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (GoalFree.orderCapacity α' (GoalFree.lot γ S).menu)
  = ∑ c, γ c * φ (GoalFree.orderCapacity α' (S c).menu)`
* `α`, `α'`: the orders (implicit), with `h0`, `h0'`: positive
* `φ`: the scale (implicit), with `hφ`: strictly increasing, `h`, `h'`: on it both capacities take
  the mean over a lot that is seen

The result is the equation of the orders. -/
theorem orderCapacity_scale_unique (h0 : 0 < α) (h0' : 0 < α') {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (h : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
        φ (orderCapacity α (lot γ S).menu) = ∑ c, γ c * φ (orderCapacity α (S c).menu))
    (h' : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
        φ (orderCapacity α' (lot γ S).menu) = ∑ c, γ c * φ (orderCapacity α' (S c).menu)) :
    α = α' := by
  obtain ⟨x, ex, hx⟩ := orderCapacity_fairLot h0
  obtain ⟨x', ex', hx'⟩ := orderCapacity_fairLot h0'
  have e : x = x' := by
    rw [← ex, ← ex']
    exact fairLot_scale (X := fun S => orderCapacity α S.menu)
      (Y := fun S => orderCapacity α' S.menu) (orderCapacity_shared h0) (orderCapacity_shared h0')
      (orderCapacity_options h0).optionsAdd (orderCapacity_options h0').optionsAdd hφ h h'
  subst e
  exact fairNumber_order hx hx'

/-- **the capacity of no order `0 < α < ∞` gives a fair lot in the place of a choice always the same
cost.**

* `h0`: `0 < α`
* `α`: the order (implicit), with `h0`: positive

The result is the negation of the axiom that leaves the cost open. -/
theorem not_lotLoss_orderCapacity (h0 : 0 < α) :
    ¬ AxiomLotLoss fun S => orderCapacity α S.menu := by
  by_cases h1 : α = 1
  · subst h1
    simp only [orderCapacity_one]
    exact not_lotLoss_klyubin
  · refine not_lotLoss_of_mean (orderCapacity_shared h0) (orderCapacity_options h0).optionsAdd
      (orderCapacity_axioms h0 h1).2 (fun h => h1 ?_) fun h => ?_
    · have := sub_eq_zero.1 h
      rw [eq_div_iff h0.ne', one_mul] at this
      exact this
    · exact (one_div_pos.2 h0).ne' (by linarith)

/-- **so the capacity of no order `0 < α < ∞` meets the fifth axiom**, on the lot in the place of a
choice, for one bit.

* `h0`: `0 < α`
* `α`: the order (implicit), with `h0`: positive

The result is the negation of the axiom. -/
theorem not_lotForChoice_orderCapacity (h0 : 0 < α) :
    ¬ AxiomLotForChoice fun S => orderCapacity α S.menu := fun h =>
  not_lotLoss_orderCapacity h0 h.lotLoss

end GoalFree

end SafeAgents
