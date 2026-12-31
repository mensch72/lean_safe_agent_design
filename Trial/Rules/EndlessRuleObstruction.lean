import Trial.Rules.EndlessRoomDifferent

/-!
# The ratio comparison behind `rule_step_lt` fails for unequal durations

This file isolates the exact analytic obstruction to extending
`SafeAgents.OpenHier.rule_step_lt` from `SameTime` to `TimeRuns`.  At `β = η`,
the rule weights are proportional to `x a⁻¹`.  If action `a` has discount `q a`
and the power term is normalized to `r`, its low value is
`q a * x a + r * (1 - q a)`.  The weighted mean below is therefore the move
step whose ratio monotonicity is used in `rule_step_lt`.
-/

namespace SafeAgents.OpenHier.TimeRunsObstruction

open Hierarchy Constrained

/-- The one-step mean at exponent `β / η = 1`, with action-dependent discounts. -/
noncomputable def harmonicDiscountMean (r : ℝ) (q x : Bool → ℝ) : ℝ :=
  (∑ a, (q a * x a + r * (1 - q a)) / x a) / ∑ a, (x a)⁻¹

/-- A rational counterexample to the ratio inequality used by `rule_step_lt`.
Here `x' a ≤ 2 * x a` for both actions, but the mean at `x'` is not at most
twice the mean at `x`.  Thus unequal action discounts invalidate the local
comparison even when `β = η`; this is not by itself a counterexample to
uniqueness of steady policies. -/
theorem harmonicDiscountMean_ratio_counterexample :
    let q : Bool → ℝ := fun a => if a then 9 / 10 else 1 / 10
    let x : Bool → ℝ := fun a => if a then 1 / 100 else 100
    let x' : Bool → ℝ := fun _ => 1 / 100
    (∀ a, x' a ≤ 2 * x a) ∧
      ¬harmonicDiscountMean 1 q x' ≤ 2 * harmonicDiscountMean 1 q x := by
  dsimp only
  constructor
  · intro a
    cases a <;> norm_num
  · norm_num [harmonicDiscountMean, Fintype.sum_bool]

namespace RoomCase

open EndlessRoomDifferent

/-- Metric parameters with `β = η = ωr = 1` and `ξ ≠ 0`. -/
noncomputable abbrev numbers : MetricPar := ⟨2, 1, 1, 1, 1, 1, 1⟩

/-- The leaving action has discount `1/10`; the staying action has discount `9/10`. -/
noncomputable def duration : Bool → ℝ
  | false => Real.log 10
  | true => Real.log (10 / 9)

/-- The action-dependent-duration room, without waypoints. -/
noncomputable abbrev data : OpenHier Unit Unit Bool Unit EndlessRoomDifferent.Room :=
  roomData numbers duration ∅ (fun _ => 0) 1 1

/-- Two positive value functions with `W' ≤ 2 * W` on `places`. -/
noncomputable def initialW : Sit Unit EndlessRoomDifferent.Room → ℝ := vals 100 (1 / 100)

noncomputable def primedW : Sit Unit EndlessRoomDifferent.Room → ℝ := vals (1 / 100) (1 / 100)

/-- Unit goal counts, hence zero power in the room. -/
noncomputable def counts : Unit → Sit Unit EndlessRoomDifferent.Room → ℝ := fun _ => vals 1 1

theorem disc_false : expFactor 1 (duration false) = 1 / 10 := by
  change expFactor 1 (Real.log 10) = _
  rw [expFactor, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem disc_true : expFactor 1 (duration true) = 9 / 10 := by
  change expFactor 1 (Real.log (10 / 9)) = _
  rw [expFactor, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem stay_false : stayExp 1 (duration false) = 9 / 10 := by
  rw [stayExp, disc_false]
  norm_num

theorem stay_true : stayExp 1 (duration true) = 1 / 10 := by
  rw [stayExp, disc_true]
  norm_num

theorem duration_pos (a : Bool) : 0 < duration a := by
  cases a
  · exact Real.log_pos (by norm_num)
  · exact Real.log_pos (by norm_num)

theorem durations_ne : duration true ≠ duration false := by
  intro h
  have hdisc := disc_true
  rw [h, disc_false] at hdisc
  norm_num at hdisc

theorem sound_data : data.Sound :=
  sound zero_le_one two_pos one_pos (fun a => (duration_pos a).le)
    (fun _ _ => le_rfl) le_rfl zero_lt_one

theorem timeRuns_data : data.TimeRuns places := timeRuns duration_pos

theorem noHand_data : data.NoHand places := noHand_empty

theorem not_sameTime_data : ¬data.SameTime places := not_sameTime durations_ne

theorem power_counts : data.powerOf counts home = 0 := by
  rw [powerOf_eq one_ne_zero]
  simp [counts, home, vals, numbers]

/-- The low value after leaving, for an arbitrary value function. -/
theorem lowAfter_false (W : Sit Unit EndlessRoomDifferent.Room → ℝ) :
    data.lowAfter counts W (⟨(), true⟩ : Σ _i, EndlessRoomDifferent.Room _i) [] false =
      9 / 10 + (1 / 10) * W away := by
  rw [lowAfter_home, power_counts, disc_false, stay_false]
  norm_num [numbers, away]

/-- The low value after staying, for an arbitrary value function. -/
theorem lowAfter_true (W : Sit Unit EndlessRoomDifferent.Room → ℝ) :
    data.lowAfter counts W (⟨(), true⟩ : Σ _i, EndlessRoomDifferent.Room _i) [] true =
      1 / 10 + (9 / 10) * W home := by
  rw [lowAfter_home, power_counts, disc_true, stay_true]
  norm_num [numbers, home]

/-- At `β = η`, the room rule is the normalized inverse-value weighting. -/
theorem rule_eq {W : Sit Unit EndlessRoomDifferent.Room → ℝ}
    (hhome : 0 < W home) (haway : 0 < W away) (a : Bool) :
    data.ruleOf W home a = (W [⟨(), a⟩])⁻¹ / ((W home)⁻¹ + (W away)⁻¹) := by
  have e : ∀ {x : ℝ}, 0 < x → x ^ (-(numbers.β / numbers.η)) = x⁻¹ := by
    intro x hx
    rw [show numbers.β / numbers.η = 1 by norm_num [numbers]]
    rw [Real.rpow_neg hx.le, Real.rpow_one]
  have hland : 0 < W [⟨(), a⟩] := by cases a <;> assumption
  rw [rule_home hhome haway, e hland, e hhome, e haway]

/-- The exact sum over the robot menu appearing in `rule_step_lt`. -/
noncomputable def moveStep (W : Sit Unit EndlessRoomDifferent.Room → ℝ) : ℝ :=
  ∑ a ∈ (data.base.model ()).robotMenu true,
    data.ruleOf W home a *
      data.lowAfter counts W (⟨(), true⟩ : Σ _i, EndlessRoomDifferent.Room _i) [] a

/-- The action discounts used by the concrete room. -/
noncomputable def discount : Bool → ℝ := fun a => if a then 9 / 10 else 1 / 10

/-- The undiscounted landing values used by the rule. -/
noncomputable def landing (W : Sit Unit EndlessRoomDifferent.Room → ℝ) : Bool → ℝ :=
  fun a => if a then W home else W away

/-- The actual `OpenHier` menu sum is the rational mean from the abstract obstruction. -/
theorem moveStep_eq_harmonicDiscountMean {W : Sit Unit EndlessRoomDifferent.Room → ℝ}
    (hhome : 0 < W home) (haway : 0 < W away) :
    moveStep W = harmonicDiscountMean 1 discount (landing W) := by
  rw [moveStep]
  change (∑ a : Bool, data.ruleOf W home a *
    data.lowAfter counts W (⟨(), true⟩ : Σ _i, EndlessRoomDifferent.Room _i) [] a) = _
  rw [harmonicDiscountMean]
  simp only [Fintype.sum_bool]
  rw [rule_eq hhome haway false, rule_eq hhome haway true, lowAfter_false, lowAfter_true]
  have hden : (W home)⁻¹ + (W away)⁻¹ ≠ 0 := by positivity
  have hfalse : W [⟨(), false⟩] = W away := rfl
  have htrue : W [⟨(), true⟩] = W home := rfl
  rw [hfalse, htrue]
  simp [discount, landing]
  field_simp [hhome.ne', haway.ne', hden]
  ring

/-- The two value functions satisfy the factor bound, but the actual room move step
reverses the strict ratio inequality. -/
theorem moveStep_ratio_counterexample :
    (∀ s ∈ places, primedW s ≤ 2 * initialW s) ∧
      ¬(moveStep primedW < 2 * moveStep initialW) := by
  have hih : 0 < initialW home := by norm_num [initialW, home, vals]
  have hia : 0 < initialW away := by norm_num [initialW, away, vals]
  have hph : 0 < primedW home := by norm_num [primedW, home, vals]
  have hpa : 0 < primedW away := by norm_num [primedW, away, vals]
  have hcounter := harmonicDiscountMean_ratio_counterexample
  dsimp only at hcounter
  constructor
  · intro s hs
    rcases eq_or hs with rfl | rfl
    · norm_num [primedW, initialW, home, vals]
    · norm_num [primedW, initialW, away, vals]
  · rw [moveStep_eq_harmonicDiscountMean hph hpa,
      moveStep_eq_harmonicDiscountMean hih hia]
    intro hlt
    apply hcounter.2
    simpa [discount, landing, initialW, primedW, home, away, vals, harmonicDiscountMean] using hlt.le

/-- **All the non-`SameTime` hypotheses of `rule_step_lt` hold in this room, but its
conclusion is false.** In particular, replacing `SameTime` by `TimeRuns` in that helper
theorem is invalid, even at `β = η` and with `NoHand`. The two value functions are an
analytic comparison pair, not asserted to be steady policies; this theorem does not by
itself refute uniqueness of consistent policies. -/
theorem rule_step_lt_timeRuns_counterexample :
    data.Sound ∧ data.StaysIn places ∧ data.TimeRuns places ∧ data.NoHand places ∧
      data.base.HandLaw ∧ 0 ≤ numbers.β ∧ numbers.β ≤ numbers.η ∧ 0 < numbers.η ∧
      (∀ s ∈ places, data.Moves s → (data.base.menuAt s).Nonempty) ∧
      (∀ s ∈ places, 0 < initialW s) ∧ (∀ s ∈ places, 0 < primedW s) ∧
      data.powerOf counts home = data.powerOf counts home ∧
      1 < (2 : ℝ) ∧ (∀ s ∈ places, primedW s ≤ 2 * initialW s) ∧
      ¬data.SameTime places ∧ ¬(moveStep primedW < 2 * moveStep initialW) := by
  have hih : 0 < initialW home := by norm_num [initialW, home, vals]
  have hia : 0 < initialW away := by norm_num [initialW, away, vals]
  have hph : 0 < primedW home := by norm_num [primedW, home, vals]
  have hpa : 0 < primedW away := by norm_num [primedW, away, vals]
  have hinitial : ∀ s ∈ places, 0 < initialW s := by
    intro s hs
    rcases eq_or hs with rfl | rfl
    · exact hih
    · exact hia
  have hprimed : ∀ s ∈ places, 0 < primedW s := by
    intro s hs
    rcases eq_or hs with rfl | rfl
    · exact hph
    · exact hpa
  refine ⟨sound_data, staysIn, timeRuns_data, noHand_data, handLaw,
    by norm_num [numbers], by norm_num [numbers], by norm_num [numbers],
    fun _ hs hm => menu hs hm, hinitial, hprimed, rfl, by norm_num,
    (moveStep_ratio_counterexample).1, not_sameTime_data,
    (moveStep_ratio_counterexample).2⟩

end RoomCase

end SafeAgents.OpenHier.TimeRunsObstruction
