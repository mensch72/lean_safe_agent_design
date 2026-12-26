import SafeAgents.GoalFree.Unique
import Trial.GoalFree.AllOrdersAbove
import Trial.GoalFree.AllOrdersBelow
import Trial.GoalFree.BitsNeeded

/-!
# Menus alone, with any scale after a seen lot: the capacities of all orders are what is left

The list `MenuAxioms` (`AllOrdersBasics.lean`) speaks of menus of laws on outcomes, without volumes
and delays: what nobody steers does not add power, more plans do not lower it, powers of separate
situations add up, after a lot that is seen it is a mean on *some* increasing scale, and the choice
between two sure outcomes gives one bit.

**Main theorem.** `menuAxioms_iff`: the metrics that meet the list are the capacities of the orders
`0 < α < ∞` (`orderCapacity α`; Klyubin's empowerment is the one of order 1) and individual power
with `ζ = 1` and `r = 0`, that is `log₂ ∑_y max_i W_i(y)`, the limit for `α → ∞`.

**Different orders give different metrics** (`orderCapacity_injective`, `power_ne_orderCapacity`),
so each metric on the list is `menuPower l` for exactly one `l ≤ 1`, the order of the mean after a
seen lot (`menuAxioms_iff_menuPower`).

**What further axioms leave.** With the plain mean of the bits after a seen lot it is order 1 alone
(`klyubin_iff`). If a fair lot in the place of a choice costs exactly one bit it is individual power
alone (`menuAxioms_lotForChoice_iff`). The axioms on options hold for all metrics on the list
(`MenuAxioms.options`).

Definition: `menuPower`.

**The proof** splits by the scale (`MenuAxioms.bits_or_mean`), that is by the order `l` of the mean
of the numbers of options `2^X`:

| Order `l` of the mean | Metric | Theorem |
|---|---|---|
| above 1 | none | `MenuAxioms.order_le_one` |
| 1 | individual power, `α = ∞` | `MenuAxioms.eq_top` |
| between 0 and 1 | `α = 1/(1 − l) > 1` | `MenuAxioms.eq_above` |
| plain mean of the bits | `α = 1` | `klyubin_iff` |
| below 0 | `α = 1/(1 − l) < 1` | `MenuAxioms.eq_below` |

For an order from 0 to 1 the theorems for individual power and for the regularised metrics apply,
since free choices among sure outcomes have the right number of options (`MenuAxioms.sureForm`,
`MenuAxioms.hasCount`). For a negative order the two bounds are proved in `AllOrdersBelow.lean` and
`AllOrdersAbove.lean`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X Y : Situation → ℝ}

/-! ### The list and equal metrics -/

/-- the list speaks of situations with their laws only.

* `hY`: `GoalFree.MenuAxioms Y`
* `X`, `Y`: two metrics (implicit), with `hY`: the second meets the axioms of the list
* `h`: they agree on all situations with their laws

The result: the first meets them too. -/
theorem MenuAxioms.congr (hY : MenuAxioms Y) (h : ∀ S : Situation, S.Ok → X S = Y S) :
    MenuAxioms X where
  toAxiomsShared := hY.toAxiomsShared.congr h
  menuOnly Ω _ M v d v' d' hM hv hd hv' hd' := by
    rw [h _ ⟨hM, hv, hd⟩, h _ ⟨hM, hv', hd'⟩]
    exact hY.menuOnly Ω M v d v' d' hM hv hd hv' hd'
  oneBit := (h _ (ok_freeChoice Bool)).trans hY.oneBit

/-- **the capacity of each order meets the list.**

* `h0`: `0 < α`
* `α`: the order (implicit), with `h0`: positive

The result is the property. -/
theorem orderCapacity_menuAxioms {α : ℝ} (h0 : 0 < α) :
    MenuAxioms fun S => orderCapacity α S.menu where
  toAxiomsShared := orderCapacity_shared h0
  menuOnly _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  oneBit := freeChoice_bool (orderCapacity_shared h0) (orderCapacity_options h0).optionsAdd

/-- **individual power with `ζ = 1` and without a discount meets the list.**

The result is the property. -/
theorem power_menuAxioms : MenuAxioms (power 1 0) where
  toAxiomsShared := (power_axioms le_rfl le_rfl).toAxiomsShared
  menuOnly := bits_seenLot_needed.2.2.2.2.1
  oneBit := bits_seenLot_needed.2.2.2.2.2

/-! ### The five cases -/

/-- a sure outcome gives the power 0, whatever its volume and its delay.

* `hX`, `ha`, `hδ`: `GoalFree.MenuAxioms X`; `0 < a`; `0 ≤ δ`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `a`: the volume (implicit), with `ha`: positive
* `δ`: the delay (implicit), with `hδ`: not negative

The result is the equation. -/
theorem MenuAxioms.sure_eq_zero (hX : MenuAxioms X) {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    X (sure a δ) = 0 :=
  (hX.menuOnly Unit (sure a δ).menu _ _ _ _ (ok_sure ha hδ).menu (fun _ => ha) (fun _ => hδ)
    (fun _ => one_pos) fun _ => le_rfl).trans (sureWorld_of hX.toAxiomsShared)

/-- a free choice among sure outcomes has as many bits as without volumes and delays.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `hX`, `ha`, `hδ`: `GoalFree.MenuAxioms X`; `∀ (i : ι), 0 < a i`; `∀ (i : ι), 0 ≤ δ i`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `ι`: the outcomes, finitely many and at least one (implicit)
* `a`: the volumes (implicit), with `ha`: positive
* `δ`: the delays (implicit), with `hδ`: not negative

The result is the equation. -/
theorem MenuAxioms.two_rpow_pick (hX : MenuAxioms X) {ι : Type} [Fintype ι] [Nonempty ι]
    {a δ : ι → ℝ} (ha : ∀ i, 0 < a i) (hδ : ∀ i, 0 ≤ δ i) :
    (2 : ℝ) ^ X (pick ι a δ) = Fintype.card ι := by
  have e : X (pick ι a δ) = X (freeChoice ι) :=
    hX.menuOnly ι (pickOne ι) _ _ _ _ (pickOne_ok ι).1 ha hδ (fun _ => one_pos) fun _ => le_rfl
  rw [e, hX.freeChoice_eq, Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.2 Fintype.card_pos)]

/-- the numbers that `SureForm` asks for: neither volumes nor delays count.

* `hX`: `GoalFree.MenuAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the property. -/
theorem MenuAxioms.sureForm (hX : MenuAxioms X) : SureForm X 0 0 where
  shared := hX.toAxiomsShared
  several ι _ _ a δ ha hδ := by
    rw [hX.two_rpow_pick ha hδ]
    simp [sureCount]
  vol := le_rfl
  rate := le_rfl
  sure ha hδ := by
    rw [hX.sure_eq_zero ha hδ]
    simp

/-- the count behind a metric with the plain mean of the numbers of options after a seen lot.

* `hX`, `h`: `GoalFree.MenuAxioms X`; `GoalFree.AxiomSeenLotMean 1 X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `h`: after a seen lot the
  number of options is the mean of the numbers

The result is the property, with the exponent 1 and the rate 0. -/
theorem MenuAxioms.hasCount (hX : MenuAxioms X) (h : AxiomSeenLotMean 1 X) : HasCount X 1 0 where
  exponent := le_rfl
  rate := le_rfl
  sure ha hδ := by
    rw [hX.sure_eq_zero ha hδ]
    simp
  lot C _ γ S := h C γ S
  several ι _ _ a δ ha hδ := by
    rw [one_mul, hX.two_rpow_pick ha hδ]
    simp

/-- **with the plain mean of the numbers of options after a seen lot it is individual power**, with
`ζ = 1` and without a discount.

* `hX`, `h`, `hS`: `GoalFree.MenuAxioms X`; `GoalFree.AxiomSeenLotMean 1 X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `h`: after a seen lot the
  number of options is the mean of the numbers
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation. -/
theorem MenuAxioms.eq_top (hX : MenuAxioms X) (h : AxiomSeenLotMean 1 X) {S : Situation}
    (hS : S.Ok) : X S = power 1 0 S := by
  have c := hX.hasCount h
  have e := le_antisymm (above c hX.toAxiomsShared hS) (below c hX.toAxiomsShared hS)
  rw [one_mul] at e
  rw [power, ← e, Real.logb_rpow two_pos (by norm_num), div_one, one_mul]

/-- **with a mean of an order between 0 and 1 it is the capacity of an order above 1.**

* `hX`, `h0`, `h1`, `h`, `hS`: `GoalFree.MenuAxioms X`; `0 < l`; `l < 1`;
  `GoalFree.AxiomSeenLotMean l X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `h`: after a seen lot the
  number of options is the mean of order `l` of the numbers
* `l`: the order of the mean (implicit), with `h0`, `h1`: between 0 and 1
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation; the order of the capacity is `1/(1 − l)`. -/
theorem MenuAxioms.eq_above (hX : MenuAxioms X) {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
    (h : AxiomSeenLotMean l X) {S : Situation} (hS : S.Ok) :
    X S = orderCapacity (1 / (1 - l)) S.menu := by
  rw [hX.sureForm.eq_betweenPower h h0 h1 hS, ← betweenPower_eq_orderCapacity h0 h1 hS]
  simp

/-- **with a mean of an order below 0 it is the capacity of an order below 1.**

* `hX`, `h0`, `h`, `hS`: `GoalFree.MenuAxioms X`; `l < 0`; `GoalFree.AxiomSeenLotMean l X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `h`: after a seen lot the
  number of options is the mean of order `l` of the numbers
* `l`: the order of the mean (implicit), with `h0`: negative
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation; the order of the capacity is `1/(1 − l)`. -/
theorem MenuAxioms.eq_below (hX : MenuAxioms X) {l : ℝ} (h0 : l < 0) (h : AxiomSeenLotMean l X)
    {S : Situation} (hS : S.Ok) : X S = orderCapacity (1 / (1 - l)) S.menu := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, l = -ρ := ⟨-l, (neg_neg l).symm⟩
  have hρ : 0 < ρ := neg_neg_iff_pos.1 h0
  have t0 : 0 < 1 + ρ := by linarith
  have e := le_antisymm (hX.le_leastValue hρ h hS) (hX.leastValue_le_two_rpow hρ h hS)
  have a1 : 1 / (1 + ρ) < 1 := (div_lt_one t0).2 (by linarith)
  rw [sub_neg_eq_add, orderCapacity_below (one_div_pos.2 t0) a1 hS, ← e,
    Real.logb_rpow two_pos (by norm_num)]
  have e2 : 1 / (1 + ρ) / (1 / (1 + ρ) - 1) = -(1 / ρ) := by
    have h1 : 1 / (1 + ρ) - 1 = -(ρ / (1 + ρ)) := by
      field_simp
      ring
    rw [h1, div_neg, div_div_div_cancel_right₀ t0.ne']
  rw [e2]
  field_simp

/-! ### The main theorem -/

/-- **the metrics on menus alone, with a mean on any increasing scale after a seen lot, are the
capacities of all orders**: those of the orders `0 < α < ∞`, among them Klyubin's empowerment with
`α = 1`, and for `α = ∞` individual power with `ζ = 1` and without a discount.

* `X`: the metric

The result is the equivalence; metrics are compared on the situations with their laws. -/
theorem menuAxioms_iff (X : Situation → ℝ) : MenuAxioms X ↔
    (∃ α, 0 < α ∧ ∀ S : Situation, S.Ok → X S = orderCapacity α S.menu) ∨
      ∀ S : Situation, S.Ok → X S = power 1 0 S := by
  constructor
  · intro hX
    rcases hX.bits_or_mean with hb | ⟨l, l0, h⟩
    · exact Or.inl ⟨1, one_pos, fun S hS => ((klyubin_iff X).1
        ⟨hX.unsteered, hX.morePlans, hX.oneAfterOther, hb, hX.menuOnly, hX.oneBit⟩ S hS).trans
          (orderCapacity_one S.menu).symm⟩
    · rcases l0.lt_or_gt with l0 | l0
      · exact Or.inl ⟨1 / (1 - l), one_div_pos.2 (by linarith), fun S hS => hX.eq_below l0 h hS⟩
      · rcases (hX.order_le_one h).lt_or_eq with l1 | rfl
        · exact Or.inl ⟨1 / (1 - l), one_div_pos.2 (by linarith),
            fun S hS => hX.eq_above l0 l1 h hS⟩
        · exact Or.inr fun S hS => hX.eq_top h hS
  · rintro (⟨α, h0, h⟩ | h)
    · exact (orderCapacity_menuAxioms h0).congr h
    · exact power_menuAxioms.congr h

/-! ### Different orders, different metrics -/

/-- **capacities of different orders differ**, for instance on a fair lot between one sure outcome
and a free choice between two.

* `h0`, `h0'`: `0 < α`; `0 < α'`
* `h`: `∀ (S : Situation), S.Ok → orderCapacity α S.menu = orderCapacity α' S.menu`
* `α`, `α'`: the orders (implicit), with `h0`, `h0'`: positive, `h`: both have the same capacities

The result is the equation of the orders. -/
theorem orderCapacity_injective {α α' : ℝ} (h0 : 0 < α) (h0' : 0 < α')
    (h : ∀ S : Situation, S.Ok → orderCapacity α S.menu = orderCapacity α' S.menu) : α = α' := by
  obtain ⟨x, ex, hx⟩ := orderCapacity_fairLot h0
  obtain ⟨x', ex', hx'⟩ := orderCapacity_fairLot h0'
  have ok : (lot (fun _ : Bool => (1 : ℝ) / 2) fun b => cond b (freeChoice Bool) (sure 1 0)).Ok :=
    ok_lot half_pos_lot half_sum_lot fun b => by
      cases b
      exacts [ok_sure one_pos le_rfl, ok_freeChoice Bool]
  have e : x = x' := by rw [← ex, ← ex', h _ ok]
  subst e
  exact fairNumber_order hx hx'

/-- **individual power is the capacity of no order below ∞.**

* `h0`: `0 < α`
* `α`: the order (implicit), with `h0`: positive

The result is a negation. -/
theorem power_ne_orderCapacity {α : ℝ} (h0 : 0 < α) :
    ¬ ∀ S : Situation, S.Ok → power 1 0 S = orderCapacity α S.menu := fun h =>
  not_lotForChoice_orderCapacity h0
    ((power_axioms le_rfl le_rfl).congr fun S hS => (h S hS).symm).lotForChoice

/-- **The metrics on menus alone, by the order of the mean after a seen lot.**

* `l`: the order of the mean of the numbers of options after a seen lot, at most 1; the order 0
  stands for the plain mean of the bits
* `S`: the situation

The result is a real, in bits: individual power for `l = 1`, else the capacity of the order
`1/(1 − l)`, so Klyubin's empowerment for `l = 0`. -/
noncomputable def menuPower (l : ℝ) (S : Situation) : ℝ :=
  if l = 1 then power 1 0 S else orderCapacity (1 / (1 - l)) S.menu

/-- **each metric on the list is `menuPower l` for exactly one `l ≤ 1`, and each of these meets the
list.**

* `X`: the metric

The result is the equivalence; metrics are compared on the situations with their laws. -/
theorem menuAxioms_iff_menuPower (X : Situation → ℝ) :
    MenuAxioms X ↔ ∃! l, l ≤ 1 ∧ ∀ S : Situation, S.Ok → X S = menuPower l S := by
  have below : ∀ {l : ℝ}, l < 1 → menuPower l = fun S => orderCapacity (1 / (1 - l)) S.menu :=
    fun {l} h => funext fun S => ite_eq_right h.ne
  have top : menuPower 1 = power 1 0 := funext fun S => ite_eq_left rfl
  have pos : ∀ {l : ℝ}, l < 1 → 0 < 1 / (1 - l) := fun h => one_div_pos.2 (sub_pos.2 h)
  constructor
  · intro hX
    have ex : ∃ l, l ≤ 1 ∧ ∀ S : Situation, S.Ok → X S = menuPower l S := by
      rcases (menuAxioms_iff X).1 hX with ⟨α, h0, h⟩ | h
      · have l1 : 1 - 1 / α < 1 := sub_lt_self 1 (one_div_pos.2 h0)
        refine ⟨1 - 1 / α, l1.le, fun S hS => ?_⟩
        rw [below l1, h S hS, sub_sub_cancel, one_div_one_div]
      · exact ⟨1, le_rfl, fun S hS => by rw [top, h S hS]⟩
    obtain ⟨l, l1, h⟩ := ex
    refine ⟨l, ⟨l1, h⟩, fun l' ⟨l1', h'⟩ => ?_⟩
    have e : ∀ S : Situation, S.Ok → menuPower l' S = menuPower l S := fun S hS =>
      (h' S hS).symm.trans (h S hS)
    rcases l1.lt_or_eq with l1 | rfl <;> rcases l1'.lt_or_eq with l1' | rfl
    · rw [below l1, below l1'] at e
      have := orderCapacity_injective (pos l1') (pos l1) e
      rw [one_div, one_div] at this
      linarith [inv_injective this]
    · rw [below l1, top] at e
      exact (power_ne_orderCapacity (pos l1) e).elim
    · rw [below l1', top] at e
      exact (power_ne_orderCapacity (pos l1') fun S hS => (e S hS).symm).elim
    · rfl
  · rintro ⟨l, ⟨l1, h⟩, _⟩
    rcases l1.lt_or_eq with l1 | rfl
    · rw [below l1] at h
      exact (orderCapacity_menuAxioms (pos l1)).congr h
    · rw [top] at h
      exact power_menuAxioms.congr h

/-! ### Further axioms -/

/-- **the axioms on options follow from the list**: among them, that over a choice between two
separate situations the numbers of options add up, and that outcomes that no plan reaches do not
count.

* `hX`: `GoalFree.MenuAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the list of the axioms on options. -/
theorem MenuAxioms.options (hX : MenuAxioms X) : OptionAxioms X := by
  rcases (menuAxioms_iff X).1 hX with ⟨α, h0, h⟩ | h
  · exact (orderCapacity_options h0).congr h
  · exact ((optionsMean_iff _).2 ⟨1, 0, le_rfl, le_rfl, fun S _ => (one_mul _).symm⟩).1.congr h

/-- **if in addition a fair lot in the place of a choice costs exactly one bit, individual power
alone is left.**

* `X`: the metric

The result is the equivalence. -/
theorem menuAxioms_lotForChoice_iff (X : Situation → ℝ) :
    MenuAxioms X ∧ AxiomLotForChoice X ↔ ∀ S : Situation, S.Ok → X S = power 1 0 S := by
  constructor
  · rintro ⟨hX, hl⟩
    rcases (menuAxioms_iff X).1 hX with ⟨α, h0, h⟩ | h
    · refine (not_lotForChoice_orderCapacity h0 fun S T hS hT => ?_).elim
      have e := hl S T hS hT
      rwa [h _ (hS.coin hT), h _ (hS.choice hT)] at e
    · exact h
  · exact fun h => ⟨power_menuAxioms.congr h,
      ((power_axioms le_rfl le_rfl).congr h).lotForChoice⟩

end GoalFree

end SafeAgents
