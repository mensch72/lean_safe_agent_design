import Trial.GoalFree.ProspectsFamilyAxioms

/-!
# The family of metrics for random times meets its list of axioms (trial, for review)

`ProspectsFamily.lean` has for each order `β` between 0 and 1 a metric on prospects, where delays
are random and plans may fail. This file adds `ζ` times the individual power for the order 1, and
shows that each member of the family meets the axioms of the family on situations, asked of
prospects.

**Main results**, for `0 < β ≤ 1`, `ζ ≥ 1` and `r ≥ 0`.

* **`prospectFamily_axioms`**: the metric meets the list `ProspectOptionAxioms`, and after a lot
  that is seen it takes the mean of order `β` of the numbers of options.
* **`prospectFamily_toProspect`**: on situations it is `familyPower β ζ r`.

**Status**: proved with the standard axioms only; no `sorry`. Definition for review:
`prospectFamily`.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

/-- **The family of metrics for prospects**, in bits: `prospectBetween β ζ r` for an order `β`
between 0 and 1, and `ζ` times the individual power for `β = 1`.

* `β`: the order of the mean after a seen lot, meant to be positive and at most 1
* `ζ`, `r`: the exponent of the chances and the rate of time, as in `power ζ r`
* `S`: the prospect

The result is the number of bits. -/
noncomputable def prospectFamily (β ζ r : ℝ) (S : Prospect) : ℝ :=
  if β = 1 then ζ * prospectPower ζ r S else prospectBetween β ζ r S

variable {β ζ r : ℝ}

/-! ### Outcomes out of reach -/

/-- outcomes that no plan can bring about keep the laws of a prospect.

* `[Fintype Ω]`: `Ω` is finite
* `v`: a number for each outcome (implicit)
* `hS`, `hv`: `S.Ok`; `∀ (y : Ω), 0 < v y`
* `S`: the prospect (implicit), with `hS`: its laws
* `Ω`: the further outcomes (implicit), `v`: their volumes (implicit), with `hv`: positive

The result is `Prospect.Ok` for the new prospect. -/
theorem Prospect.Ok.idle {S : Prospect} (hS : S.Ok) {Ω : Type} [Fintype Ω] {v : Ω → ℝ}
    (hv : ∀ y, 0 < v y) : (S.idle v).Ok where
  mass := fun a => by
    refine le_trans (le_of_eq ((Fintype.sum_sum_type _).trans ?_)) (hS.mass a)
    exact (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun _ _ => rfl)).trans (add_zero _)
  later := fun a y => by
    cases y with
    | inl y => exact hS.later a y
    | inr z => rfl
  vol := fun y => by
    cases y with
    | inl y => exact hS.vol y
    | inr z => exact hv z
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    exact ⟨a, Sum.inl y, h⟩

/-- outcomes that no plan can bring about do not change the greatest sum.

* `[Fintype Ω]`: `Ω` is finite
* `v`: a number for each outcome
* `α`, `z`, `s`: a number (implicit)
* `hα`, `hz`: `0 < α`; `0 < z`
* `S`: the prospect, `Ω`: the further outcomes (implicit), `v`: their volumes
* `α`, `z`, `s` (implicit): the order, the exponent and the rate, with `hα`, `hz`: positive

The result is the equation. -/
theorem Prospect.bestSum_idle (S : Prospect) {Ω : Type} [Fintype Ω] (v : Ω → ℝ) {α z s : ℝ}
    (hα : 0 < α) (hz : 0 < z) : (S.idle v).bestSum α z s = S.bestSum α z s := by
  have e : ∀ (n : ℕ) (h : Fin n → S.Opt) (w : Fin n → ℝ),
      rowSum α z (S.idle v).vol (fun i => (S.idle v).disc s (h i)) w
        = rowSum α z S.vol (fun i => S.disc s (h i)) w := fun n h w => by
    refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) rfl
      (Finset.sum_eq_zero fun y _ => ?_)).trans (add_zero _))
    have h0 : meanOrder α w (fun i => (S.idle v).disc s (h i) (Sum.inr y)) = 0 := by
      have h1 : ∀ i, (S.idle v).disc s (h i) (Sum.inr y) = 0 := fun i =>
        congrArg ENNReal.toReal ((meanDisc_eq_zero_iff s _).2 rfl)
      rw [meanOrder, Finset.sum_eq_zero fun i _ => by rw [h1, Real.zero_rpow hα.ne', mul_zero],
        Real.zero_rpow (one_div_pos.2 hα).ne']
    rw [h0, Real.zero_rpow hz.ne', mul_zero]
  exact congrArg sSup (Set.ext fun t => exists_congr fun n => exists_congr fun h =>
    exists_congr fun w => and_congr_right fun _ => by rw [← e n h w])

/-! ### The axioms -/

/-- **For each order `β` between 0 and 1 the metric on prospects meets the axioms of the family, and
after a lot that is seen it takes the mean of order `β` of the numbers of options.**

* `β`: the order of the mean after a seen lot, meant to be positive and at most 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β < 1`; `1 ≤ ζ`; `0 ≤ r`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0

The result is the conjunction of the lists. -/
theorem prospectBetween_axioms (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ProspectOptionAxioms (prospectBetween β ζ r) ∧
      Prospect.AxiomSeenLotMean β (prospectBetween β ζ r) := by
  have z1 := one_le_betweenExp h0.le hζ
  have hz : (0 : ℝ) < 1 + (ζ - 1) * β := one_pos.trans_le z1
  have ho := one_lt_betweenOrder h0 h1 hζ
  have a0 := one_pos.trans ho
  have hb : (0 : ℝ) < 1 - β := sub_pos.2 h1
  have hs : 0 ≤ ζ * r * β / (1 + (ζ - 1) * β) :=
    div_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hζ) hr) h0.le) hz.le
  have pos : ∀ {S : Prospect}, S.Ok → 0 < S.bestSum ((1 + (ζ - 1) * β) / (1 - β))
      (1 + (ζ - 1) * β) (ζ * r * β / (1 + (ζ - 1) * β)) := fun hS => hS.bestSum_pos hs a0 hz.le
  have le : ∀ {S T : Prospect}, S.Ok → S.bestSum ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
      (ζ * r * β / (1 + (ζ - 1) * β)) ≤ T.bestSum ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
      (ζ * r * β / (1 + (ζ - 1) * β)) → prospectBetween β ζ r S ≤ prospectBetween β ζ r T :=
    fun hS h => mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (pos hS) h)
      (one_div_pos.2 h0).le
  have two : ∀ {S : Prospect}, S.Ok → (2 : ℝ) ^ (β * prospectBetween β ζ r S)
      = S.bestSum ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
        (ζ * r * β / (1 + (ζ - 1) * β)) := fun hS => by
    rw [prospectBetween, ← mul_assoc, mul_one_div_cancel h0.ne', one_mul,
      Real.rpow_logb two_pos (by norm_num) (pos hS)]
  have mean : Prospect.AxiomSeenLotMean β (prospectBetween β ζ r) := fun C _ γ S hγ hγ1 hS => by
    rw [two (Prospect.ok_lot hγ hγ1 hS), Prospect.bestSum_lot hγ hγ1 hS hs a0 hz.le]
    exact Finset.sum_congr rfl fun c _ => by rw [two (hS c)]
  refine ⟨⟨⟨fun S Ω _ κ hS hκ hn => ?_, fun Ω _ v A B _ _ P Q hP hQ h => ?_, fun S T hS hT => ?_,
    ⟨fun x => 2 ^ (β * x), fun x y h => Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (mul_lt_mul_of_pos_left h h0), mean⟩⟩, fun S Ω _ v hS hv => ?_, fun S T hS hT => ?_⟩, mean⟩
  · exact le (hS.noise hκ hn) (hS.bestSum_noise_le hs ho.le z1 hκ)
  · exact le hP (Prospect.bestSum_within_le hs ho.le z1 hP hQ h)
  · rw [prospectBetween, Prospect.bestSum_andThen hS hT hs a0 hz.le,
      Real.logb_mul (pos hS).ne' (pos hT).ne', mul_add]
    rfl
  · rw [prospectBetween, S.bestSum_idle v a0 hz]
    rfl
  · have he : (1 + (ζ - 1) * β) / (1 - β)
        / ((1 + (ζ - 1) * β) / (1 - β) - (1 + (ζ - 1) * β)) = 1 / β := by
      have : (1 + (ζ - 1) * β) / (1 - β) - (1 + (ζ - 1) * β)
          = (1 + (ζ - 1) * β) * β / (1 - β) := by
        field_simp
        ring
      rw [this]
      field_simp
    have hlt : 1 + (ζ - 1) * β < (1 + (ζ - 1) * β) / (1 - β) := by
      rw [lt_div_iff₀ hb]
      nlinarith [mul_pos hz h0]
    have key : ∀ {S : Prospect}, S.Ok → (2 : ℝ) ^ prospectBetween β ζ r S
        = S.bestSum ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
          (ζ * r * β / (1 + (ζ - 1) * β)) ^ (1 / β) := fun hS => by
      rw [← two hS, ← Real.rpow_mul zero_le_two]
      congr 1
      field_simp
    have h := Prospect.bestSum_choice hS hT hs hz hlt
    rw [he] at h
    rw [key (hS.choice hT), key hS, key hT, h]

/-- the two axioms on options for `ζ` times the individual power, for each `ζ > 0`.

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `h0`, `hr`: `0 < ζ`; `0 ≤ r`
* `ζ` (implicit), with `h0`: positive
* `r` (implicit), with `hr`: at least 0

The result is their conjunction. -/
theorem prospectPower_optionsAdd (h0 : 0 < ζ) (hr : 0 ≤ r) :
    Prospect.AxiomOutOfReach (fun S => ζ * prospectPower ζ r S) ∧
      Prospect.AxiomOptionsAdd (fun S => ζ * prospectPower ζ r S) := by
  refine ⟨fun S Ω _ v hS hv => ?_, fun S T hS hT => ?_⟩
  · have e : prospectValue ζ r (S.idle v) = prospectValue ζ r S := by
      refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) rfl
        (Finset.sum_eq_zero fun y _ => ?_)).trans (add_zero _))
      have h1 : (S.idle v).best r (Sum.inr y) = 0 :=
        congrArg ENNReal.toReal (iSup_eq_bot.2 fun a => (meanDisc_eq_zero_iff r _).2 rfl)
      rw [h1, Real.zero_rpow h0.ne', mul_zero]
    show ζ * (1 / ζ * Real.logb 2 (prospectValue ζ r (S.idle v))) = _
    rw [e]
    rfl
  · show (2 : ℝ) ^ (ζ * prospectPower ζ r (S.choice T)) = 2 ^ (ζ * prospectPower ζ r S)
      + 2 ^ (ζ * prospectPower ζ r T)
    rw [two_rpow_prospectPower h0 hr (hS.choice hT), two_rpow_prospectPower h0 hr hS,
      two_rpow_prospectPower h0 hr hT, prospectValue_choice]

/-- **`ζ` times the individual power meets the axioms of the family on prospects, and after a lot
that is seen its number of options is the mean of the numbers.**

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0

The result is the conjunction of the lists. -/
theorem prospectPower_options (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ProspectOptionAxioms (fun S => ζ * prospectPower ζ r S) ∧
      Prospect.AxiomSeenLotMean 1 (fun S => ζ * prospectPower ζ r S) := by
  have h0 : 0 < ζ := one_pos.trans_le hζ
  refine ⟨⟨(prospect_axioms hζ hr).toProspectShared.smul h0, (prospectPower_optionsAdd h0 hr).1,
    (prospectPower_optionsAdd h0 hr).2⟩, fun C _ γ S hγ hγ1 hS => ?_⟩
  simp only [one_mul]
  rw [two_rpow_prospectPower h0 hr (Prospect.ok_lot hγ hγ1 hS), prospectValue_lot ζ r hγ hS]
  exact Finset.sum_congr rfl fun c _ => by rw [two_rpow_prospectPower h0 hr (hS c)]

/-- **Each member of the family on prospects meets the axioms of the family on situations, asked of
prospects, and after a lot that is seen it takes the mean of order `β` of the numbers of options.**

* `β`: the order of the mean after a seen lot, meant to be positive and at most 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `β` (implicit), with `h0`, `h1`: positive and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0

The result is the conjunction of the lists. -/
theorem prospectFamily_axioms (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ProspectOptionAxioms (prospectFamily β ζ r) ∧
      Prospect.AxiomSeenLotMean β (prospectFamily β ζ r) := by
  rcases h1.eq_or_lt with rfl | h1
  · have e : prospectFamily 1 ζ r = fun S => ζ * prospectPower ζ r S :=
      funext fun S => ite_eq_left rfl
    rw [e]
    exact prospectPower_options hζ hr
  · have e : prospectFamily β ζ r = prospectBetween β ζ r := funext fun S => ite_eq_right h1.ne
    rw [e]
    exact prospectBetween_axioms h0 h1 hζ hr

/-! ### On situations -/

/-- the discounted chance where the delay is fixed.

* `a`: a plan
* `y`: an outcome
* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `s`: the rate, `a`: the plan, `y`: the outcome

The result is the equation. -/
theorem disc_toProspect {S : Situation} (hS : S.Ok) (s : ℝ) (a : S.menu.Opt) (y : S.Out) :
    S.toProspect.disc s a y = Real.exp (-(s * S.delay y)) * S.menu.law a y := by
  show (meanDisc s (ENNReal.ofReal (S.menu.law a y) • Measure.dirac (S.delay y))).toReal = _
  rw [meanDisc_smul, meanDisc_dirac, ENNReal.toReal_mul, ENNReal.toReal_ofReal (law_nonneg hS y a),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

/-- on situations the greatest sum is that of `Orders.lean`.

* `α`, `z`, `s`: a number (implicit)
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `0 < α`; `0 ≤ z`
* `S`: the situation (implicit), with `hS`: its laws
* `α`, `z`, `s` (implicit), with `hs`: a rate that is not negative, `hα`: a positive order, `hz`: an
  exponent that is not negative

The result is the equation. -/
theorem bestSum_toProspect {S : Situation} (hS : S.Ok) {α z s : ℝ} (hs : 0 ≤ s) (hα : 0 < α)
    (hz : 0 ≤ z) : S.toProspect.bestSum α z s = orderValue α z s S := by
  have e : ∀ {J : Type} [Fintype J] (h : J → S.menu.Opt) {w : J → ℝ}, (∀ j, 0 ≤ w j) →
      rowSum α z S.vol (fun j (y : S.Out) => S.toProspect.disc s (h j) y) w
        = ∑ y, S.vol y ^ (1 - z) * (Real.exp (-(s * S.delay y))
          * meanOrder α w fun j => S.menu.law (h j) y) ^ z := fun h w hw => by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← meanOrder_smul hα hw (fun j => law_nonneg hS y (h j)) (Real.exp_pos _).le]
    exact congrArg (fun m => S.vol y ^ (1 - z) * m ^ z)
      (congrArg (meanOrder α w) (funext fun j => disc_toProspect hS s (h j) y))
  apply le_antisymm
  · refine Prospect.bestSum_le fun n (h : Fin n → S.menu.Opt) w hw => ?_
    obtain ⟨p, hp, hF⟩ := exists_push hw h
    refine le_trans (le_of_eq ((e h hw.1).trans ?_)) (orderSum_le hα hz s hp)
    exact Finset.sum_congr rfl fun y _ => congrArg (fun m => S.vol y ^ (1 - z)
      * (Real.exp (-(s * S.delay y)) * m) ^ z) (congrArg (· ^ (1 / α))
        (hF fun i => S.menu.law i y ^ α).symm)
  · refine orderValue_le α z s fun p hp => ?_
    exact (e (fun i => i) hp.1).ge.trans
      (hS.toProspect.rowSum_le hs hα hz (J := S.menu.Opt) (fun i => i) hp)

/-- **On situations the family on prospects is the family of `Family.lean`.**

* `β`: the order of the mean after a seen lot, meant to be positive and at most 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `hS`: `S.Ok`
* `β` (implicit), with `h0`, `h1`: positive and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation. -/
theorem prospectFamily_toProspect (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    {S : Situation} (hS : S.Ok) : prospectFamily β ζ r S.toProspect = familyPower β ζ r S := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [familyPower_one, prospectFamily, ite_eq_left rfl, prospectPower_toProspect ζ r hS]
  · have z1 := one_le_betweenExp h0.le hζ
    have hz : (0 : ℝ) < 1 + (ζ - 1) * β := one_pos.trans_le z1
    rw [familyPower_between h0 h1, prospectFamily, ite_eq_right h1.ne, prospectBetween,
      betweenPower, betweenValue_eq_orderValue h0 h1 hζ r hS, bestSum_toProspect hS
        (div_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hζ) hr) h0.le) hz.le)
        (one_pos.trans (one_lt_betweenOrder h0 h1 hζ)) hz.le]

end GoalFree

end SafeAgents
