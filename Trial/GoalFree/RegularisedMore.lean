import Trial.GoalFree.OptionsMean

/-!
# The entropy-regularised version of Klyubin's empowerment: further axioms (trial, for review)

`OptionsMean.lean` and `RegUnique.lean` say which axiom separates `ζ · power ζ r` from `regKlyubin ζ
r`. Here are the verdicts on the other axioms of `Situations.lean` and `Differences.lean`.

**A fair lot in the place of a choice.** `regKlyubin_coin_le`, `regKlyubin_coin_eq_iff`: it costs
the regularised version at least `ζ`, and exactly `ζ` only if both situations have the same value.
(`ζ · power ζ r` always loses exactly `ζ`, `options_coin`.) `not_lotLoss_of_regOrder`: so no metric
that ranks the situations as the regularised version does loses the same through every such lot.

**The other axioms** (for `ζ > 0` and real `r`, if nothing else is said):

| axiom | `power ζ r` | `regKlyubin ζ r` |
|---|---|---|
| `AxiomSmallTarget` | `ζ > 1` | `ζ > 1` |
| `AxiomSooner` | `r > 0` | `r > 0` |
| `AxiomNoChoice` | `ζ = 1`, `r = 0` | `ζ = 1`, `r = 0` |
| `AxiomMenuOnly` | `ζ = 1`, `r = 0` | `ζ = 1`, `r = 0` |
| `AxiomPlanBound` | `ζ = 1`, `r ≥ 0` | `ζ = 1`, `r ≥ 0` |
| `AxiomPlanBoundLarge` | `ζ ≥ 1`, `r ≥ 0` | `ζ ≥ 1`, `r ≥ 0` |
| `AxiomNowhereBest` | always | never |
| `AxiomLosesHalf` | never | `ζ = 1`, `r = 0` (among `ζ ≥ 1`, `r ≥ 0`) |

So on the axioms about volumes, delays and the number of plans the two metrics agree for all
numbers; they differ where chance is averaged, and on a further plan that is nowhere the surest.

`not_unsteered_menuVersion`: the version for menus, which treats all outcomes alike, fails the first
axiom for `ζ > 1`. This is why `regKlyubin` takes the entropy relative to the volumes.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### A lot in the place of a choice -/

/-- **a fair lot between two situations in the place of the choice**: the mean of the two values,
minus `ζ − 1`.

* `hζ`, `hr`, `hS`, `hT`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem regKlyubin_coin {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S T : Situation} (hS : S.Ok)
    (hT : T.Ok) : regKlyubin ζ r (S.coin T)
      = (regKlyubin ζ r S + regKlyubin ζ r T) / 2 - (ζ - 1) := by
  have h2 : (sure 2 0).Ok := ok_sure two_pos le_rfl
  have h := regKlyubin_lot ζ r Bool (fun _ => 1 / 2) (fun b => (cond b S T).andThen (sure 2 0))
    half_pos_lot half_sum_lot fun b => (ok_cond hS hT b).andThen h2
  rw [← coin_eq_lot (regAxioms_regKlyubin hζ hr).shared hS hT, Fintype.sum_bool] at h
  have e : ∀ U : Situation, U.Ok →
      regKlyubin ζ r (U.andThen (sure 2 0)) = regKlyubin ζ r U - (ζ - 1) := fun U hU => by
    rw [regKlyubin_andThen ζ r U _ hU h2, regKlyubin_sure, Real.logb_self_eq_one one_lt_two]
    ring
  simp only [Bool.cond_true, Bool.cond_false] at h
  rw [h, e S hS, e T hT]
  ring

/-- the value of the choice between two situations.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `ζ`, `r`: the two numbers of the metric, any reals
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem regKlyubin_choice_eq (ζ r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    regKlyubin ζ r (S.choice T)
      = Real.logb 2 (2 ^ regKlyubin ζ r S + 2 ^ regKlyubin ζ r T) := by
  rw [← regKlyubin_choice ζ r S T hS hT, Real.logb_rpow two_pos (by norm_num)]

/-- **a fair lot in the place of a choice costs the regularised version at least `ζ`.**

* `hζ`, `hr`, `hS`, `hT`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws

The result is the inequality. -/
theorem regKlyubin_coin_le {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S T : Situation} (hS : S.Ok)
    (hT : T.Ok) : regKlyubin ζ r (S.coin T) ≤ regKlyubin ζ r (S.choice T) - ζ := by
  rw [regKlyubin_coin hζ hr hS hT, regKlyubin_choice_eq ζ r hS hT]
  linarith [(mid_le_logb (regKlyubin ζ r S) (regKlyubin ζ r T)).1]

/-- **the loss is exactly `ζ` only for two situations of the same value.**

* `hζ`, `hr`, `hS`, `hT`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws

The result is the equivalence. -/
theorem regKlyubin_coin_eq_iff {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S T : Situation} (hS : S.Ok)
    (hT : T.Ok) : regKlyubin ζ r (S.coin T) = regKlyubin ζ r (S.choice T) - ζ ↔
      regKlyubin ζ r S = regKlyubin ζ r T := by
  rw [regKlyubin_coin hζ hr hS hT, regKlyubin_choice_eq ζ r hS hT,
    ← (mid_le_logb (regKlyubin ζ r S) (regKlyubin ζ r T)).2]
  constructor <;> intro h <;> linarith

/-- **the individual power, times `ζ`, always loses exactly `ζ`.**

* `hζ`, `hr`, `hS`, `hT`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem options_coin {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S T : Situation} (hS : S.Ok)
    (hT : T.Ok) : ζ * power ζ r (S.coin T) = ζ * power ζ r (S.choice T) - ζ := by
  rw [(power_axioms hζ hr).lotForChoice S T hS hT]
  ring

/-- the free choice among sure outcomes of volume 1 that come at once has `log₂` of their number.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hζ`: `0 ≤ ζ`
* `ζ`: the exponent (implicit), with `hζ`: not negative
* `r`: the rate of time, any real
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem regKlyubin_freeChoice {ζ : ℝ} (hζ : 0 ≤ ζ) (r : ℝ) (B : Type) [Fintype B] [Nonempty B] :
    regKlyubin ζ r (freeChoice B) = Real.logb 2 (Fintype.card B) := by
  rw [regKlyubin_unit ζ r (S := freeChoice B) (fun _ => rfl) fun _ => rfl]
  exact regKlyubinEmpowerment_pickOne hζ B

/-- **for no metric that ranks the situations as the regularised version does does the lot in the
place of the choice always cost the same**: a lot between two rooms with two doors each and one
between a room with one door and one with four have the same value, and the two choices have not.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `h`: `∀ (S T : GoalFree.Situation), S.Ok → T.Ok → (X S ≤ X T ↔ GoalFree.regKlyubin ζ r S ≤
  GoalFree.regKlyubin ζ r T)`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative
* `X`: the metric (implicit), with `h`: it ranks two situations as `regKlyubin ζ r` does

The result is the negation of the axiom. -/
theorem not_lotLoss_of_regOrder {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {X : Situation → ℝ}
    (h : ∀ S T : Situation, S.Ok → T.Ok →
      (X S ≤ X T ↔ regKlyubin ζ r S ≤ regKlyubin ζ r T)) : ¬ AxiomLotLoss X := by
  rintro ⟨k, -, H⟩
  have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have o2 := ok_freeChoice Bool
  have o4 := ok_freeChoice (Fin 4)
  have ζ0 := zero_le_one.trans hζ
  have l4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
  have e1 : regKlyubin ζ r (sure 1 0) = 0 := regKlyubin_sureWorld ζ r
  have e2 : regKlyubin ζ r (freeChoice Bool) = 1 := by
    rw [regKlyubin_freeChoice ζ0, Fintype.card_bool]
    exact Real.logb_self_eq_one one_lt_two
  have e4 : regKlyubin ζ r (freeChoice (Fin 4)) = 2 := by
    rw [regKlyubin_freeChoice ζ0, Fintype.card_fin]
    exact l4
  have a : regKlyubin ζ r ((freeChoice Bool).coin (freeChoice Bool))
      = regKlyubin ζ r ((sure 1 0).coin (freeChoice (Fin 4))) := by
    rw [regKlyubin_coin hζ hr o2 o2, regKlyubin_coin hζ hr o1 o4, e1, e2, e4]
    ring
  have b : regKlyubin ζ r ((freeChoice Bool).choice (freeChoice Bool)) = 2 := by
    rw [regKlyubin_choice_eq ζ r o2 o2, e2, Real.rpow_one, show (2 : ℝ) + 2 = 4 by norm_num, l4]
  have d : regKlyubin ζ r ((sure 1 0).choice (freeChoice (Fin 4))) = Real.logb 2 5 := by
    rw [regKlyubin_choice_eq ζ r o1 o4, e1, e4]
    norm_num
  have e : X ((freeChoice Bool).coin (freeChoice Bool))
      = X ((sure 1 0).coin (freeChoice (Fin 4))) :=
    le_antisymm ((h _ _ (o2.coin o2) (o1.coin o4)).2 a.le)
      ((h _ _ (o1.coin o4) (o2.coin o2)).2 a.ge)
  rw [H _ _ o2 o2, H _ _ o1 o4] at e
  have e' := sub_left_injective e
  refine two_ne_logb_five (b.symm.trans (Eq.trans ?_ d))
  exact le_antisymm ((h _ _ (o2.choice o2) (o1.choice o4)).1 e'.le)
    ((h _ _ (o1.choice o4) (o2.choice o2)).1 e'.ge)

/-- **the regularised version fails the fifth axiom, also with an open loss.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative

The result is the negation of the axiom. -/
theorem not_lotLoss_regKlyubin {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ¬ AxiomLotLoss (regKlyubin ζ r) := not_lotLoss_of_regOrder hζ hr fun _ _ _ _ => Iff.rfl

/-! ### Volumes and delays -/

/-- **a sure outcome of smaller volume has more of it exactly for `ζ > 1`.**

* `ζ`, `r`: the two numbers of the metric, any reals

The result is the equivalence. -/
theorem regKlyubin_smallTarget_iff (ζ r : ℝ) : AxiomSmallTarget (regKlyubin ζ r) ↔ 1 < ζ := by
  constructor
  · intro H
    have h := H 1 2 0 one_pos one_lt_two le_rfl
    rw [regKlyubin_sure, regKlyubin_sure, Real.logb_one, Real.logb_self_eq_one one_lt_two] at h
    linarith
  · intro hζ a b δ ha hab _
    rw [regKlyubin_sure, regKlyubin_sure]
    have h := mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two ha hab) (sub_pos.2 hζ)
    linarith

/-- **a sure outcome that comes later has less of it exactly for `r > 0`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real

The result is the equivalence. -/
theorem regKlyubin_sooner_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomSooner (regKlyubin ζ r) ↔ 0 < r := by
  have hc : ∀ a : ℝ, ζ * r / Real.log 2 * a = r * (ζ / Real.log 2 * a) := fun a => by ring
  have hl : 0 < ζ / Real.log 2 := div_pos hζ log_two_pos
  constructor
  · intro H
    have h := H 1 0 1 one_pos le_rfl one_pos
    rw [regKlyubin_sure, regKlyubin_sure, hc, hc] at h
    by_contra h0
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hl.le
    linarith
  · intro hr a δ δ' ha hδ hδ'
    rw [regKlyubin_sure, regKlyubin_sure]
    have h := mul_lt_mul_of_pos_left hδ' (div_pos (mul_pos hζ hr) log_two_pos)
    linarith

/-- two sure outcomes decide the numbers `ζ = 1` and `r = 0`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time (implicit)
* `h1`: a sure outcome of volume 2 that comes at once has the value 0
* `h2`: so has one of volume 1 after the time 1

The result is the pair of the two equations. -/
theorem numbers_of_sure {ζ r : ℝ} (hζ : 0 < ζ) (h1 : regKlyubin ζ r (sure 2 0) = 0)
    (h2 : regKlyubin ζ r (sure 1 1) = 0) : ζ = 1 ∧ r = 0 := by
  rw [regKlyubin_sure, Real.logb_self_eq_one one_lt_two] at h1
  rw [regKlyubin_sure, Real.logb_one, mul_zero, neg_zero, zero_sub, mul_one, neg_eq_zero,
    div_eq_zero_iff, or_iff_left log_two_pos.ne', mul_eq_zero, or_iff_right hζ.ne'] at h2
  exact ⟨by linarith, h2⟩

/-- **with one plan only the regularised version is always 0 exactly for `ζ = 1` and `r = 0`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real

The result is the equivalence. -/
theorem regKlyubin_noChoice_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomNoChoice (regKlyubin ζ r) ↔ ζ = 1 ∧ r = 0 := by
  constructor
  · exact fun H => numbers_of_sure hζ (H (sure 2 0) (ok_sure two_pos le_rfl) fun _ _ => rfl)
      (H (sure 1 1) (ok_sure one_pos zero_le_one) fun _ _ => rfl)
  · rintro ⟨rfl, rfl⟩ S hS h
    rw [regKlyubin_one]
    exact klyubin_noChoice S hS h

/-- **the regularised version reads the menu only exactly for `ζ = 1` and `r = 0`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real

The result is the equivalence. -/
theorem regKlyubin_menuOnly_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomMenuOnly (regKlyubin ζ r) ↔ ζ = 1 ∧ r = 0 := by
  constructor
  · intro H
    have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
    have h0 : regKlyubin ζ r (sure 1 0) = 0 := regKlyubin_sureWorld ζ r
    have h1 : regKlyubin ζ r (sure 2 0) = regKlyubin ζ r (sure 1 0) :=
      H Unit (sure 1 0).menu (fun _ => 2) (fun _ => 0) (fun _ => 1) (fun _ => 0) o1.menu
        (fun _ => two_pos) (fun _ => le_rfl) (fun _ => one_pos) fun _ => le_rfl
    have h2 : regKlyubin ζ r (sure 1 1) = regKlyubin ζ r (sure 1 0) :=
      H Unit (sure 1 0).menu (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) o1.menu
        (fun _ => one_pos) (fun _ => zero_le_one) (fun _ => one_pos) fun _ => le_rfl
    exact numbers_of_sure hζ (h1.trans h0) (h2.trans h0)
  · rintro ⟨rfl, rfl⟩ Ω _ M v d v' d' _ _ _ _ _
    rw [regKlyubin_one, regKlyubin_one]
    rfl

/-! ### The number of plans as a bound -/

/-- if no plan has a positive worth, the regularised version is at most Klyubin's empowerment.

* `hS`, `h`: `S.Ok`; `∀ (i : S.menu.Opt), GoalFree.planWorth ζ r S i ≤ 0`
* `ζ`, `r`: the two numbers of the metric (implicit)
* `S`: the situation (implicit), with `hS`: its laws, `h`: no plan has a positive worth

The result is the inequality. -/
theorem regKlyubin_le_klyubin {ζ r : ℝ} {S : Situation} (hS : S.Ok)
    (h : ∀ i, planWorth ζ r S i ≤ 0) : regKlyubin ζ r S ≤ klyubin S := by
  obtain ⟨p, hp, e⟩ := exists_planCapacity hS.menu (planWorth ζ r S)
  rw [regKlyubin, e]
  have h1 := info_le_klyubin hS.menu hp
  have h2 : ∑ i, p i * planWorth ζ r S i ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 i) (h i)
  show _ ≤ klyubinEmpowerment S.menu
  linarith

/-- the mean delay of a plan counts against it, if the rate of time is not negative.

* `hζ`, `hr`, `hS`: `0 ≤ ζ`; `0 ≤ r`; `S.Ok`
* `ζ`: the exponent (implicit), with `hζ`: not negative
* `r`: the rate of time (implicit), with `hr`: not negative
* `S`: the situation (implicit), with `hS`: its laws
* `i`: the plan

The result is the inequality. -/
theorem delay_worth_nonpos {ζ r : ℝ} (hζ : 0 ≤ ζ) (hr : 0 ≤ r) {S : Situation} (hS : S.Ok)
    (i : S.menu.Opt) :
    ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y) ≤ 0 :=
  Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos ((hS.menu i).1 y) <| by
    have := mul_nonneg (div_nonneg (mul_nonneg hζ hr) log_two_pos.le) (hS.delay y)
    linarith

/-- **the regularised version is always at most `log₂` of the number of plans exactly for `ζ = 1`
and `r ≥ 0`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real

The result is the equivalence. -/
theorem regKlyubin_planBound_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomPlanBound (regKlyubin ζ r) ↔ ζ = 1 ∧ 0 ≤ r := by
  constructor
  · intro H
    have key : ∀ a δ : ℝ, 0 < a → 0 ≤ δ →
        -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ ≤ 0 := fun a δ ha hδ => by
      rw [← regKlyubin_sure]
      refine (H (sure a δ) (ok_sure ha hδ)).trans (le_of_eq ?_)
      show Real.logb 2 ((Fintype.card Unit : ℕ) : ℝ) = 0
      simp
    have h1 := key 2 0 two_pos le_rfl
    have h2 := key (2⁻¹) 0 (by norm_num) le_rfl
    have h3 := key 1 1 one_pos zero_le_one
    rw [Real.logb_self_eq_one one_lt_two] at h1
    rw [Real.logb_inv, Real.logb_self_eq_one one_lt_two] at h2
    rw [Real.logb_one] at h3
    refine ⟨by linarith, ?_⟩
    by_contra h0
    have := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hζ (not_le.1 h0)) log_two_pos
    linarith
  · rintro ⟨rfl, hr⟩ S hS
    refine (regKlyubin_le_klyubin hS fun i => ?_).trans (klyubin_planBound S hS)
    unfold planWorth
    rw [sub_self, zero_mul, zero_add]
    exact delay_worth_nonpos zero_le_one hr hS i

/-- **if every volume is at least 1, the bound by the number of plans holds exactly for `ζ ≥ 1` and
`r ≥ 0`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real

The result is the equivalence. -/
theorem regKlyubin_planBoundLarge_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomPlanBoundLarge (regKlyubin ζ r) ↔ 1 ≤ ζ ∧ 0 ≤ r := by
  constructor
  · intro H
    have key : ∀ a δ : ℝ, 1 ≤ a → 0 ≤ δ →
        -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ ≤ 0 := fun a δ ha hδ => by
      rw [← regKlyubin_sure]
      refine (H (sure a δ) (ok_sure (zero_lt_one.trans_le ha) hδ) fun _ => ha).trans (le_of_eq ?_)
      show Real.logb 2 ((Fintype.card Unit : ℕ) : ℝ) = 0
      simp
    have h1 := key 2 0 one_le_two le_rfl
    have h3 := key 1 1 le_rfl zero_le_one
    rw [Real.logb_self_eq_one one_lt_two] at h1
    rw [Real.logb_one] at h3
    refine ⟨by linarith, ?_⟩
    by_contra h0
    have := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hζ (not_le.1 h0)) log_two_pos
    linarith
  · rintro ⟨hζ1, hr⟩ S hS hv
    refine (regKlyubin_le_klyubin hS fun i => ?_).trans (klyubin_planBound S hS)
    have h1 : relEnt (S.menu.law i) S.vol ≤ 0 := Finset.sum_nonpos fun y _ => by
      have h0 := (hS.menu i).1 y
      refine mul_nonpos_of_nonneg_of_nonpos h0 (Real.logb_nonpos one_lt_two
        (div_nonneg h0 (hS.vol y).le) (div_le_one_of_le₀ (le_trans ?_ (hv y)) (hS.vol y).le))
      rw [← (hS.menu i).2]
      exact Finset.single_le_sum (fun y _ => (hS.menu i).1 y) (Finset.mem_univ y)
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hζ1) h1)
      (delay_worth_nonpos hζ.le hr hS i)

/-! ### Chance -/

/-- **if with chance one half nothing comes of the plan, the regularised version is always halved
exactly for `ζ = 1` and `r = 0`**, among `ζ ≥ 1` and `r ≥ 0`.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative

The result is the equivalence. -/
theorem regKlyubin_losesHalf_iff {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    AxiomLosesHalf (regKlyubin ζ r) ↔ ζ = 1 ∧ r = 0 := by
  constructor
  · intro H
    have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
    have h0 : regKlyubin ζ r (sure 1 0) = 0 := regKlyubin_sureWorld ζ r
    have h1 := H (sure 1 0) 1 0 o1 one_pos le_rfl
    have h2 := H (sure 1 0) 1 1 o1 one_pos zero_le_one
    rw [regKlyubin_coin hζ hr o1 o1, h0] at h1
    rw [regKlyubin_coin hζ hr o1 (ok_sure one_pos zero_le_one), h0] at h2
    have h3 : ζ = 1 := by linarith
    refine numbers_of_sure (zero_lt_one.trans_le hζ) ?_ (by linarith)
    rw [regKlyubin_sure, h3]
    ring
  · rintro ⟨rfl, rfl⟩ S a δ hS ha hδ
    rw [regKlyubin_one, regKlyubin_one]
    exact klyubin_losesHalf S a δ hS ha hδ

/-- if all plans have the same entropy `h`, the menu version is Klyubin's empowerment minus
`(ζ − 1) h`.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hh`: `M.Ok`; `∀ (i : M.Opt), GoalFree.bitsEntropy (M.law i) = h`
* `ζ`: the number of the metric
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `h`: the common entropy (implicit), with `hh`: the equations

The result is the equation. -/
theorem regKlyubinEmpowerment_of_entropy (ζ : ℝ) {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok)
    {h : ℝ} (hh : ∀ i, bitsEntropy (M.law i) = h) :
    regKlyubinEmpowerment ζ M = klyubinEmpowerment M - (ζ - 1) * h := by
  have e : ∀ p, IsLaw p → ∑ i, p i * bitsEntropy (M.law i) = h := fun p hp => by
    rw [Finset.sum_congr rfl fun i _ => by rw [hh i], ← Finset.sum_mul, hp.2, one_mul]
  have := exists_law M
  apply le_antisymm
  · refine ciSup_le fun p => ?_
    rw [e p.1 p.2]
    linarith [info_le_klyubin hM p.2]
  · obtain ⟨p, hp, h1⟩ := exists_klyubin hM
    have h2 : info M p - (ζ - 1) * ∑ i, p i * bitsEntropy (M.law i)
        ≤ regKlyubinEmpowerment ζ M := by
      have h3 := le_planCapacity hM (planWorth ζ 0 ⟨Ω, M, fun _ => 1, fun _ => 0⟩) hp
      have h4 : ∀ i : M.Opt, planWorth ζ 0 ⟨Ω, M, fun _ => 1, fun _ => 0⟩ i
          = -((ζ - 1) * h) := fun i => by
        rw [← hh i]
        simp only [planWorth, relEnt, bitsEntropy, div_one, mul_zero, Finset.sum_const_zero,
          add_zero, mul_neg, neg_neg]
      rw [Finset.sum_congr rfl fun i _ => by rw [h4 i], ← Finset.sum_mul, hp.2, one_mul] at h3
      rw [regKlyubinEmpowerment_eq, e p hp]
      show _ ≤ planCapacity M _
      linarith
    rw [e p hp] at h2
    rw [h1]
    exact h2

/-- **a further plan that is for no outcome the surest way can raise the regularised version**, for
all numbers `ζ` and `r`: the example is the one for Klyubin's empowerment, whose three plans have
the same entropy.

* `ζ`, `r`: the two numbers of the metric, any reals

The result is the negation of the axiom. -/
theorem not_nowhereBest_regKlyubin (ζ r : ℝ) : ¬ AxiomNowhereBest (regKlyubin ζ r) := fun H => by
  obtain ⟨h1, h2⟩ := twoOfThree_ok
  obtain ⟨e1, e2⟩ := klyubin_twoOfThree
  have h := H (Fin 3) (fun _ => 1) (fun _ => 0) twoOfThree thirdPlan (fun _ => one_pos)
    (fun _ => le_rfl) h1 h2 fun y => by
      fin_cases y
      · exact ⟨true, by show thirdPlan 0 ≤ (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 0
                        norm_num [thirdPlan]⟩
      · exact ⟨true, by show thirdPlan 1 ≤ (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 1
                        norm_num [thirdPlan]⟩
      · exact ⟨false, by show thirdPlan 2 ≤ (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) 2
                         norm_num [thirdPlan]⟩
  have l : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have b1 : ∀ i, bitsEntropy (twoOfThree.law i) = 1 := by
    rintro (_ | _)
    · show -∑ y, (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y * Real.logb 2 ((![0, 1 / 2, 1 / 2] :
        Fin 3 → ℝ) y) = 1
      rw [Fin.sum_univ_three]
      norm_num [l]
    · show -∑ y, (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) y * Real.logb 2 ((![1 / 2, 1 / 2, 0] :
        Fin 3 → ℝ) y) = 1
      rw [Fin.sum_univ_three]
      norm_num [l]
  have b2 : ∀ i, bitsEntropy ((twoOfThree.add thirdPlan).law i) = 1 := by
    rintro (_ | i)
    · show -∑ y, thirdPlan y * Real.logb 2 (thirdPlan y) = 1
      rw [Fin.sum_univ_three]
      norm_num [thirdPlan, l]
    · exact b1 i
  have h3 : (twoOfThree.add thirdPlan).Ok := h1.add h2.1 h2.2
  rw [regKlyubin_unit ζ r (fun _ => rfl) fun _ => rfl,
    regKlyubin_unit ζ r (fun _ => rfl) fun _ => rfl] at h
  have h4 : regKlyubinEmpowerment ζ (twoOfThree.add thirdPlan)
      = regKlyubinEmpowerment ζ twoOfThree := h
  rw [regKlyubinEmpowerment_of_entropy ζ h3 b2, regKlyubinEmpowerment_of_entropy ζ h1 b1, e1,
    e2] at h4
  exact logb_three_halves_ne (by linarith)

/-! ### Why the entropy is taken relative to the volumes -/

/-- **the version for menus, which treats all outcomes alike, fails the first axiom for `ζ > 1`**:
to merge two equally likely outcomes of a single plan raises it from `−(ζ − 1)` to 0.

* `hζ`: `1 < ζ`
* `ζ`: the number of the metric (implicit), with `hζ`: greater than 1

The result is the negation of the axiom for this metric. -/
theorem not_unsteered_menuVersion {ζ : ℝ} (hζ : 1 < ζ) :
    ¬ AxiomUnsteered fun S => regKlyubinEmpowerment ζ S.menu := fun H => by
  have hM : (Menu.single fun _ : Bool => 1 / (Fintype.card Bool : ℝ)).Ok :=
    Menu.ok_single (fun _ => by positivity) (by simp)
  have hS : (⟨Bool, Menu.single fun _ => 1 / (Fintype.card Bool : ℝ), fun _ => 1, fun _ => 0⟩ :
      Situation).Ok := ⟨hM, fun _ => one_pos, fun _ => le_rfl⟩
  have hκ : IsChannel fun (_ : Bool) (_ : Unit) => (1 : ℝ) :=
    ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
  have h1 : regKlyubinEmpowerment ζ
      ((Menu.single fun _ : Bool => 1 / (Fintype.card Bool : ℝ)).garble fun _ (_ : Unit) => 1)
        ≤ regKlyubinEmpowerment ζ (Menu.single fun _ : Bool => 1 / (Fintype.card Bool : ℝ)) :=
    H ⟨Bool, Menu.single fun _ => 1 / (Fintype.card Bool : ℝ), fun _ => 1, fun _ => 0⟩ Unit
      (fun _ _ => 1) (fun _ => 0) hS hκ (fun _ => ⟨true, one_ne_zero⟩) fun _ _ _ => le_rfl
  have h2 := ((regKlyubinEmpowerment_ge hζ.le (hM.garble hκ.1 hκ.2)).trans h1).trans_eq
    (regKlyubinEmpowerment_even hζ.le Bool)
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, Fintype.card_unit,
    Nat.cast_one, Real.logb_one] at h2
  linarith

end GoalFree

end SafeAgents
