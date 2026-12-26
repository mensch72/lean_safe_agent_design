import Trial.GoalFree.OrderLoss
import Trial.GoalFree.RegularisedMore

/-!
# A coin in the place of a choice costs at least the unit

The axiom `AxiomLotForChoice` says that a fair coin in the place of a choice between two situations
always costs the same. Another version says that it costs *at least* the unit, and exactly the unit
if and only if both situations are equally good (`AxiomCoinAtLeast`). This file shows where it
holds.

* Within the family between the version of the EMPO paper (`β = 0`) and `ζ` times the individual
  power (`β = 1`) it holds exactly for `β < 1`, and the unit is `ζ`
  (`familyPower_coinAtLeast_iff`). The exact cost, always the same, holds exactly for `β = 1`
  (`familyPower_lotLoss_iff`).
* What the coin costs beyond the unit is `log₂` of the plain mean of the two numbers of options
  minus `log₂` of their mean of order `β` (`familyPower_coin_loss`).
* The list of the family together with this version holds exactly for the family without its end
  `β = 1` (`coinAtLeast_family_iff`). For metrics on which options add up, and which take some mean
  after a seen lot, the version fails for the plain mean of the options only (`coinAtLeast_iff`); it
  allows orders below 0.
* If one asks for "exactly the unit *only* if both are equally good" and lets the unit be any
  number, the version says nothing about `β = 1`: with a unit below `ζ` it holds there, but only
  because the coin never costs exactly that much (`coinOnlyIf_power`).
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β ζ r u : ℝ}

/-! ### The axiom -/

/-- **A fair coin in the place of the choice between two separate situations costs at least `u`**,
and exactly `u` if and only if the two situations are equally good.

* `u`: the unit
* `X`: the metric

The result is a proposition. -/
def CoinAtLeast (u : ℝ) (X : Situation → ℝ) : Prop := ∀ S T : Situation, S.Ok → T.Ok →
  X (S.coin T) ≤ X (S.choice T) - u ∧ (X (S.coin T) = X (S.choice T) - u ↔ X S = X T)

/-- **A coin costs at least the unit, and exactly the unit if and only if both situations are
equally good**; the unit is left open.

* `X`: the metric

The result is a proposition. -/
def AxiomCoinAtLeast (X : Situation → ℝ) : Prop := ∃ u : ℝ, 0 < u ∧ CoinAtLeast u X

/-- the unit is what the coin costs between two sure outcomes.

* `h`: the axiom with the unit `u`
* `X`: the metric (implicit)
* `u`: the unit (implicit)

The result is the equation. -/
theorem CoinAtLeast.unit (h : CoinAtLeast u X) :
    u = X ((sure 1 0).choice (sure 1 0)) - X ((sure 1 0).coin (sure 1 0)) := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  linarith [(h _ _ o1 o1).2.2 rfl]

/-- the axiom depends only on the values for situations with their laws.

* `h`: the axiom for `X`
* `e`: `X` and `Y` agree on all situations with their laws
* `X`, `Y`: the two metrics (implicit)
* `u`: the unit (implicit)

The result is the axiom for `Y`. -/
theorem CoinAtLeast.congr {Y : Situation → ℝ} (h : CoinAtLeast u X)
    (e : ∀ S : Situation, S.Ok → Y S = X S) : CoinAtLeast u Y := fun S T hS hT => by
  rw [e _ (hS.coin hT), e _ (hS.choice hT), e _ hS, e _ hT]
  exact h S T hS hT

/-- **if a coin always costs the same, this version fails**, unless all situations are equally good.

* `h`: a coin always costs the same
* `hS`, `hT`: the laws of `S` and `T`
* `ne`: `S` and `T` are not equally good
* `X`: the metric (implicit)
* `S`, `T`: two situations (implicit)

The result is the negation of the axiom. -/
theorem not_coinAtLeast_of_lotLoss (h : AxiomLotLoss X) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    (ne : X S ≠ X T) : ¬ AxiomCoinAtLeast X := by
  rintro ⟨u, -, hu⟩
  obtain ⟨c, -, hc⟩ := h
  have e := (hu S S hS hS).2.2 rfl
  rw [hc S S hS hS] at e
  refine ne ((hu S T hS hT).2.1 ?_)
  rw [hc S T hS hT]
  linarith

/-! ### Where it holds -/

/-- the mean of an order below 1 of two numbers of options, in bits: at most the plain mean of the
numbers, and equal to it only for equal numbers.

* `h0`, `h1`: the order is not 0, and below 1
* `hm`: `m` is the mean of this order, in bits
* `β`: the order (implicit)
* `m`: the mean, in bits (implicit)
* `x`, `t`: the two numbers of options, in bits (implicit)

The result is the conjunction of the inequality and the case of equality. -/
theorem orderMean_le_logb (h0 : β ≠ 0) (h1 : β < 1) {m x t : ℝ}
    (hm : (2 : ℝ) ^ (β * m) = (2 ^ (β * x) + 2 ^ (β * t)) / 2) :
    m ≤ Real.logb 2 (2 ^ x + 2 ^ t) - 1 ∧ (m = Real.logb 2 (2 ^ x + 2 ^ t) - 1 ↔ x = t) := by
  have hb := mid_le_logb x t
  suffices H : x ≠ t → m < Real.logb 2 (2 ^ x + 2 ^ t) - 1 by
    have E : x = t → m = Real.logb 2 (2 ^ x + 2 ^ t) - 1 := by
      rintro rfl
      rw [add_self_div_two] at hm
      rw [mul_left_cancel₀ h0 (eq_of_two_rpow hm), ← hb.2.2 rfl, add_self_div_two]
    refine ⟨?_, fun h => by_contra fun ne => (H ne).ne h, E⟩
    rcases eq_or_ne x t with h | h
    · exact (E h).le
    · exact (H h).le
  intro ne
  rcases h0.lt_or_gt with neg | pos
  · -- below 0 the mean of order `β` is at most the mean in bits
    have h2 := (mid_le_logb (β * x) (β * t)).1
    have e : Real.logb 2 ((2 : ℝ) ^ (β * x) + 2 ^ (β * t)) - 1 = β * m := by
      rw [show (2 : ℝ) ^ (β * x) + 2 ^ (β * t) = 2 ^ (β * m) * 2 by rw [hm]; ring,
        Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' two_ne_zero,
        Real.logb_rpow two_pos (by norm_num), Real.logb_self_eq_one one_lt_two,
        add_sub_cancel_right]
    rw [e] at h2
    have h3 : m ≤ (x + t) / 2 := by
      by_contra hlt
      have := mul_lt_mul_of_neg_left (not_le.1 hlt) neg
      linarith
    exact h3.trans_lt (lt_of_le_of_ne hb.1 fun h => ne (hb.2.1 h))
  · have px : (0 : ℝ) < 2 ^ x := Real.rpow_pos_of_pos two_pos _
    have pt : (0 : ℝ) < 2 ^ t := Real.rpow_pos_of_pos two_pos _
    have ne' : (2 : ℝ) ^ x ≠ 2 ^ t := fun h => ne (eq_of_two_rpow h)
    have c := (Real.strictConcaveOn_rpow pos h1).2 (Set.mem_Ici.2 px.le) (Set.mem_Ici.2 pt.le) ne'
      one_half_pos one_half_pos (add_halves 1)
    simp only [smul_eq_mul] at c
    rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm x, mul_comm t,
      show 1 / 2 * (2 : ℝ) ^ (β * x) + 1 / 2 * 2 ^ (β * t) = 2 ^ (β * m) by rw [hm]; ring,
      mul_comm β m, Real.rpow_mul two_pos.le,
      Real.rpow_lt_rpow_iff (Real.rpow_pos_of_pos two_pos _).le (by positivity) pos] at c
    have l := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos two_pos _) c
    rw [Real.logb_rpow two_pos (by norm_num),
      show 1 / 2 * (2 : ℝ) ^ x + 1 / 2 * 2 ^ t = (2 ^ x + 2 ^ t) / 2 by ring,
      Real.logb_div (add_pos px pt).ne' two_ne_zero, Real.logb_self_eq_one one_lt_two] at l
    exact l

/-- the value of a choice, if options add up.

* `ho`: options add up
* `hS`, `hT`: the laws of `S` and `T`
* `X`: the metric (implicit)
* `S`, `T`: the two situations (implicit)

The result is the equation. -/
theorem choice_logb (ho : AxiomOptionsAdd X) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    X (S.choice T) = Real.logb 2 (2 ^ X S + 2 ^ X T) := by
  rw [← ho S T hS hT, Real.logb_rpow two_pos (by norm_num)]

/-- **a metric that takes the mean of an order below 1, other than 0, meets this version**; the unit
is `1 − X(a sure outcome of volume 2)`.

* `hX`: the four shared axioms
* `ho`: options add up
* `hm`: the metric takes the mean of order `β` after a seen lot
* `h0`, `h1`: the order is not 0, and below 1
* `X`: the metric (implicit)
* `β`: the order (implicit)

The result is the axiom with this unit. -/
theorem coinAtLeast_of_mean (hX : AxiomsShared X) (ho : AxiomOptionsAdd X)
    (hm : AxiomSeenLotMean β X) (h0 : β ≠ 0) (h1 : β < 1) :
    CoinAtLeast (1 - X (sure 2 0)) X := fun S T hS hT => by
  have e := coin_mean hX hm hS hT
  have h : (2 : ℝ) ^ (β * (X (S.coin T) - X (sure 2 0)))
      = (2 ^ (β * X S) + 2 ^ (β * X T)) / 2 := by
    rw [mul_sub, Real.rpow_sub two_pos, e, mul_div_assoc, mul_comm, div_mul_cancel₀]
    exact (Real.rpow_pos_of_pos two_pos _).ne'
  have k := orderMean_le_logb h0 h1 h
  rw [choice_logb ho hS hT]
  refine ⟨by linarith [k.1], ?_⟩
  rw [← k.2]
  constructor <;> intro h <;> linarith

/-- **a metric that takes the mean in bits meets this version**, with the same unit.

* `hX`: the four shared axioms
* `ho`: options add up
* `hb`: after a seen lot the metric is the mean, in bits
* `X`: the metric (implicit)

The result is the axiom with this unit. -/
theorem coinAtLeast_of_bits (hX : AxiomsShared X) (ho : AxiomOptionsAdd X)
    (hb : AxiomSeenLotBits X) : CoinAtLeast (1 - X (sure 2 0)) X := fun S T hS hT => by
  have h2 : (sure 2 0).Ok := ok_sure two_pos le_rfl
  have e : X (S.coin T) = (X S + X T) / 2 + X (sure 2 0) := by
    rw [coin_eq_lot hX hS hT, hb Bool _ _ half_pos_lot half_sum_lot
      fun b => (ok_cond hS hT b).andThen h2, Fintype.sum_bool]
    show 1 / 2 * X (S.andThen (sure 2 0)) + 1 / 2 * X (T.andThen (sure 2 0)) = _
    rw [hX.oneAfterOther S _ hS h2, hX.oneAfterOther T _ hT h2]
    ring
  have k := mid_le_logb (X S) (X T)
  rw [choice_logb ho hS hT, e]
  refine ⟨by linarith [k.1], ?_⟩
  rw [← k.2]
  constructor <;> intro h <;> linarith

/-- **among the metrics on which options add up, and which take some mean after a seen lot, this
version fails for the plain mean of the options only.**

* `hX`: the option axioms
* `hs`: the metric takes some mean after a seen lot
* `X`: the metric (implicit)

The result is the equivalence. -/
theorem coinAtLeast_iff (hX : OptionAxioms X) (hs : AxiomSeenLot X) :
    AxiomCoinAtLeast X ↔ ¬ AxiomSeenLotOptions X := by
  have h := hX.shared hs
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have u0 : 0 < 1 - X (sure 2 0) := by linarith [hX.sure_two_le h]
  constructor
  · intro hc hl
    refine not_coinAtLeast_of_lotLoss (hX.lotLoss_of_mean hl) (ok_freeChoice Bool) o1 ?_ hc
    rw [freeChoice_bool h hX.optionsAdd, sureWorld_of h]
    exact one_ne_zero
  · intro hl
    rcases seenLot_form h ⟨_, ok_freeChoice Bool, freeChoice_bool h hX.optionsAdd⟩ with
      hb | ⟨l, l0, hm⟩
    · exact ⟨_, u0, coinAtLeast_of_bits h hX.optionsAdd hb⟩
    · have hm' : AxiomSeenLotMean l X := hm
      refine ⟨_, u0, coinAtLeast_of_mean h hX.optionsAdd hm' l0
        (lt_of_le_of_ne (order_le_one h hX.optionsAdd hm') ?_)⟩
      rintro rfl
      exact hl fun C _ γ S hγ hγ1 hS => by simpa only [one_mul] using hm C γ S hγ hγ1 hS

/-! ### The family between the two ends -/

/-- **within the family this version holds exactly for `β < 1`, and the unit is `ζ`.**

* `h0`, `h1`: `β` lies between 0 and 1
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `u`: the unit
* `β`, `ζ`, `r`: the numbers of the metric (implicit)

The result is the equivalence. -/
theorem familyPower_coinAtLeast_iff (h0 : 0 ≤ β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (u : ℝ) :
    CoinAtLeast u (familyPower β ζ r) ↔ β < 1 ∧ u = ζ := by
  obtain ⟨hX, hs, -⟩ := familyPower_axioms h0 h1 hζ hr
  have h := hX.shared hs
  have e : 1 - familyPower β ζ r (sure 2 0) = ζ := by
    rw [familyPower_sure hζ β r two_pos 0, Real.logb_self_eq_one one_lt_two]
    ring
  have key : β < 1 → CoinAtLeast ζ (familyPower β ζ r) := fun hβ => by
    suffices H : CoinAtLeast (1 - familyPower β ζ r (sure 2 0)) (familyPower β ζ r) by rwa [e] at H
    rcases h0.eq_or_lt with rfl | hpos
    · rw [familyPower_zero] at h hX ⊢
      exact coinAtLeast_of_bits h hX.optionsAdd (regAxioms_regKlyubin hζ hr).seenLotBits
    · exact coinAtLeast_of_mean h hX.optionsAdd (familyPower_mean hpos h1 hζ hr).2 hpos.ne' hβ
  constructor
  · intro hu
    rcases h1.eq_or_lt with rfl | hβ
    · exfalso
      have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
      have hl : AxiomLotLoss (familyPower 1 ζ r) :=
        ⟨ζ, one_pos.trans_le hζ, fun S T hS hT => by
          rw [familyPower_one]
          exact options_coin hζ hr hS hT⟩
      have u0 : 0 < u := by
        rw [hu.unit, familyPower_one]
        show 0 < ζ * power ζ r _ - ζ * power ζ r _
        rw [options_coin hζ hr o1 o1]
        linarith
      refine not_coinAtLeast_of_lotLoss hl (ok_freeChoice Bool) o1 ?_ ⟨u, u0, hu⟩
      rw [freeChoice_bool h hX.optionsAdd, sureWorld_of h]
      exact one_ne_zero
    · exact ⟨hβ, hu.unit.trans (key hβ).unit.symm⟩
  · rintro ⟨hβ, rfl⟩
    exact key hβ

/-- **within the family a coin always costs the same exactly for `β = 1`.**

* `h0`, `h1`: `β` lies between 0 and 1
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `β`, `ζ`, `r`: the numbers of the metric (implicit)

The result is the equivalence. -/
theorem familyPower_lotLoss_iff (h0 : 0 ≤ β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    AxiomLotLoss (familyPower β ζ r) ↔ β = 1 := by
  constructor
  · intro h
    by_contra hβ
    obtain ⟨hX, hs, -⟩ := familyPower_axioms h0 h1 hζ hr
    have hS := hX.shared hs
    refine not_coinAtLeast_of_lotLoss h (ok_freeChoice Bool)
      (ok_sure (a := 1) one_pos (le_refl (0 : ℝ))) ?_ ⟨ζ, one_pos.trans_le hζ,
        (familyPower_coinAtLeast_iff h0 h1 hζ hr ζ).2 ⟨lt_of_le_of_ne h1 hβ, rfl⟩⟩
    rw [freeChoice_bool hS hX.optionsAdd, sureWorld_of hS]
    exact one_ne_zero
  · rintro rfl
    exact ⟨ζ, one_pos.trans_le hζ, fun S T hS hT => by
      rw [familyPower_one]
      exact options_coin hζ hr hS hT⟩

/-- **what the coin costs beyond the unit**: `log₂` of the plain mean of the two numbers of options
minus `log₂` of their mean of order `β`.

* `h0`, `h1`: `0 < β`, `β ≤ 1`
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `hS`, `hT`: the laws of `S` and `T`
* `β`, `ζ`, `r`: the numbers of the metric (implicit)
* `S`, `T`: the two situations (implicit)

The result is the equation. -/
theorem familyPower_coin_loss (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    familyPower β ζ r (S.choice T) - familyPower β ζ r (S.coin T) = ζ
      + (Real.logb 2 ((2 ^ familyPower β ζ r S + 2 ^ familyPower β ζ r T) / 2)
        - 1 / β * Real.logb 2
          ((2 ^ (β * familyPower β ζ r S) + 2 ^ (β * familyPower β ζ r T)) / 2)) := by
  obtain ⟨hX, hm⟩ := familyPower_mean h0 h1 hζ hr
  have h := hX.shared (seenLot_of_mean h0 hm)
  have p : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have e := congrArg (Real.logb 2) (coin_mean h hm hS hT)
  rw [Real.logb_rpow two_pos (by norm_num), Real.logb_mul (p _).ne'
    (half_pos (add_pos (p _) (p _))).ne', Real.logb_rpow two_pos (by norm_num),
    familyPower_sure hζ β r two_pos 0, Real.logb_self_eq_one one_lt_two] at e
  rw [choice_logb hX.optionsAdd hS hT, Real.logb_div (add_pos (p _) (p _)).ne' two_ne_zero,
    Real.logb_self_eq_one one_lt_two]
  have e' : familyPower β ζ r (S.coin T) = -(ζ - 1) + 1 / β * Real.logb 2
      ((2 ^ (β * familyPower β ζ r S) + 2 ^ (β * familyPower β ζ r T)) / 2) := by
    refine mul_left_cancel₀ h0.ne' ?_
    rw [e]
    field_simp
    ring
  rw [e']
  ring

/-- **the list of the family together with this version of the coin axiom**: it holds exactly for
the metrics of the family with `β < 1`.

* `X`: the metric

The result is the equivalence. -/
theorem coinAtLeast_family_iff (X : Situation → ℝ) :
    (OptionAxioms X ∧ AxiomSeenLot X ∧ AxiomLotNoGain X ∧ AxiomCoinAtLeast X) ↔
      ∃ β ζ r : ℝ, 0 ≤ β ∧ β < 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ S : Situation, S.Ok → X S = familyPower β ζ r S := by
  constructor
  · rintro ⟨hX, hs, hg, u, -, hu⟩
    obtain ⟨β, ζ, r, h0, h1, hζ, hr, e⟩ := (family_iff X).1 ⟨hX, hs, hg⟩
    exact ⟨β, ζ, r, h0, ((familyPower_coinAtLeast_iff h0 h1 hζ hr u).1
      (hu.congr fun S hS => (e S hS).symm)).1, hζ, hr, e⟩
  · rintro ⟨β, ζ, r, h0, h1, hζ, hr, e⟩
    obtain ⟨hX, hs, hg⟩ := (family_iff X).2 ⟨β, ζ, r, h0, h1.le, hζ, hr, e⟩
    exact ⟨hX, hs, hg, ζ, one_pos.trans_le hζ,
      ((familyPower_coinAtLeast_iff h0 h1.le hζ hr ζ).2 ⟨h1, rfl⟩).congr e⟩

/-- **if the unit may be any number and only "only if" is asked for, the version holds for `ζ` times
the individual power as well, but emptily**: with a unit below `ζ` a coin costs more than the unit,
and never exactly the unit.

* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `hu`: the unit is below `ζ`
* `hS`, `hT`: the laws of `S` and `T`
* `ζ`, `r`: the numbers of the metric (implicit)
* `u`: the unit (implicit)
* `S`, `T`: the two situations (implicit)

The result is the conjunction of the inequality and of the fact that equality never holds. -/
theorem coinOnlyIf_power (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (hu : u < ζ) {S T : Situation} (hS : S.Ok)
    (hT : T.Ok) : familyPower 1 ζ r (S.coin T) ≤ familyPower 1 ζ r (S.choice T) - u ∧
      familyPower 1 ζ r (S.coin T) ≠ familyPower 1 ζ r (S.choice T) - u := by
  rw [familyPower_one]
  show ζ * power ζ r _ ≤ ζ * power ζ r _ - u ∧ ζ * power ζ r _ ≠ ζ * power ζ r _ - u
  rw [options_coin hζ hr hS hT]
  exact ⟨by linarith, by intro h; linarith⟩

end GoalFree

end SafeAgents
