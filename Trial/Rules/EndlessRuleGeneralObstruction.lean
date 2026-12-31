import Trial.Rules.EndlessRuleObstruction

/-!
# A uniform obstruction to the ratio argument for every `0 < β / η < 1`

For `R = 100 ^ (1 / b)`, two actions have discounts `1 / 8` and `7 / 8`.
The landing values are `1` and `1 / R`, and both primed landing values are `1 / R`.
The primed values are at most twice the original ones, but the discounted rule mean
strictly reverses the factor-two comparison whenever `0 < b < 1`.
-/

namespace SafeAgents.OpenHier.StrictDiscountGeneral

open Hierarchy Constrained

/-- The scale used in the uniform comparison family. -/
noncomputable def scale (b : ℝ) : ℝ := (100 : ℝ) ^ (1 / b)

theorem scale_pos {b : ℝ} (_hb : 0 < b) : 0 < scale b :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem one_lt_inv_of_lt_one {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : 1 < 1 / b := by
  rw [lt_div_iff₀ hb]
  simpa using hb1

theorem scale_gt {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : 100 < scale b := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (x := (100 : ℝ)) (y := 1) (z := 1 / b)
    (by norm_num) (one_lt_inv_of_lt_one hb hb1)
  simpa [scale] using h

theorem scale_rpow {b : ℝ} (hb : 0 < b) : scale b ^ b = 100 := by
  unfold scale
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
  rw [div_mul_cancel₀ _ hb.ne', Real.rpow_one]

theorem scale_inv_rpow_neg {b : ℝ} (hb : 0 < b) : (scale b)⁻¹ ^ (-b) = 100 := by
  rw [Real.inv_rpow (scale_pos hb).le, Real.rpow_neg (scale_pos hb).le, scale_rpow hb]
  norm_num

/-- Action-dependent discounts; their sum is one. -/
noncomputable def familyQ : Bool → ℝ := fun a => if a then 7 / 8 else 1 / 8

/-- The original landing values. -/
noncomputable def familyX (b : ℝ) : Bool → ℝ := fun a => if a then (scale b)⁻¹ else 1

/-- The primed landing values. -/
noncomputable def familyX' (b : ℝ) : Bool → ℝ := fun _ => (scale b)⁻¹

/-- The one-step mean at exponent `b`, with action-dependent discounts. -/
noncomputable def mean (b r : ℝ) (q x : Bool → ℝ) : ℝ :=
  (∑ a, x a ^ (-b) * (q a * x a + r * (1 - q a))) / ∑ a, x a ^ (-b)

theorem familyX'_le {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∀ a, familyX' b a ≤ 2 * familyX b a := by
  have hR := scale_gt hb hb1
  have hR0 := scale_pos hb
  have hi : 0 < (scale b)⁻¹ := inv_pos.2 hR0
  have hi1 : (scale b)⁻¹ < 1 := (inv_lt_one₀ hR0).2 (by linarith)
  intro a
  cases a <;> simp [familyX', familyX] <;> linarith

theorem mean_familyX {b : ℝ} (hb : 0 < b) :
    mean b 1 familyQ (familyX b) = (27 * scale b + 175) / (202 * scale b) := by
  have hR := scale_pos hb
  simp only [mean, Fintype.sum_bool]
  simp [familyQ, familyX, scale_inv_rpow_neg hb]
  field_simp [hR.ne']
  ring

theorem mean_familyX' {b : ℝ} (hb : 0 < b) :
    mean b 1 familyQ (familyX' b) = (scale b + 1) / (2 * scale b) := by
  have hR := scale_pos hb
  simp only [mean, Fintype.sum_bool]
  simp [familyQ, familyX', scale_inv_rpow_neg hb]
  field_simp [hR.ne']
  ring

/-- The factor-two ratio inequality fails strictly for every exponent in `(0,1)`. -/
theorem mean_ratio_counterexample {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (∀ a, familyX' b a ≤ 2 * familyX b a) ∧
      2 * mean b 1 familyQ (familyX b) < mean b 1 familyQ (familyX' b) := by
  refine ⟨familyX'_le hb hb1, ?_⟩
  rw [mean_familyX hb, mean_familyX' hb]
  have hR := scale_gt hb hb1
  have hR0 := scale_pos hb
  field_simp [hR0.ne']
  nlinarith

namespace RoomCase

open EndlessRoomDifferent

/-- Metric parameters with `η = 1`, `β = b`, and `ωr = 1`. -/
noncomputable abbrev generalNumbers (b : ℝ) : MetricPar := ⟨2, 1, 1, b, 1, 1, 1⟩

/-- Durations giving discounts `1 / 8` for leaving and `7 / 8` for staying. -/
noncomputable def generalDuration : Bool → ℝ
  | false => Real.log 8
  | true => Real.log (8 / 7)

/-- The action-dependent-duration room with exponent `b`. -/
noncomputable abbrev generalData (b : ℝ) : OpenHier Unit Unit Bool Unit Room :=
  roomData (generalNumbers b) generalDuration ∅ (fun _ => 0) 1 1

/-- Unit goal counts, hence zero power in the room. -/
noncomputable def generalCounts : Unit → Sit Unit Room → ℝ := fun _ => vals 1 1

/-- The first comparison values: `away = 1`, `home = 1 / R`. -/
noncomputable def generalInitialW (b : ℝ) : Sit Unit Room → ℝ := vals 1 (scale b)⁻¹

/-- The second comparison values: both are `1 / R`. -/
noncomputable def generalPrimedW (b : ℝ) : Sit Unit Room → ℝ :=
  vals (scale b)⁻¹ (scale b)⁻¹

/-- Landing values indexed by the robot action. -/
noncomputable def generalLanding (W : Sit Unit Room → ℝ) : Bool → ℝ :=
  fun a => if a then W home else W away

theorem generalDisc_false : expFactor 1 (generalDuration false) = 1 / 8 := by
  rw [generalDuration, expFactor, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem generalDisc_true : expFactor 1 (generalDuration true) = 7 / 8 := by
  rw [generalDuration, expFactor, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem generalStay_false : stayExp 1 (generalDuration false) = 7 / 8 := by
  rw [stayExp, generalDisc_false]
  norm_num

theorem generalStay_true : stayExp 1 (generalDuration true) = 1 / 8 := by
  rw [stayExp, generalDisc_true]
  norm_num

theorem generalDuration_pos (a : Bool) : 0 < generalDuration a := by
  cases a
  · exact Real.log_pos (by norm_num)
  · exact Real.log_pos (by norm_num)

theorem generalDurations_ne : generalDuration true ≠ generalDuration false := by
  intro h
  have hdisc := generalDisc_true
  rw [h, generalDisc_false] at hdisc
  norm_num at hdisc

theorem generalPower_counts (b : ℝ) : (generalData b).powerOf generalCounts home = 0 := by
  rw [powerOf_eq one_ne_zero]
  simp [generalCounts, home, vals]

theorem generalSound (b : ℝ) : (generalData b).Sound :=
  sound zero_le_one two_pos one_pos (fun a => (generalDuration_pos a).le)
    (fun _ _ => le_rfl) le_rfl zero_lt_one

theorem generalTimeRuns (b : ℝ) : (generalData b).TimeRuns places :=
  timeRuns generalDuration_pos

theorem generalNoHand (b : ℝ) : (generalData b).NoHand places := noHand_empty

theorem generalNot_sameTime (b : ℝ) : ¬(generalData b).SameTime places :=
  not_sameTime generalDurations_ne

theorem generalCountsOn_exists (b : ℝ) (p : Sit Unit Room → Bool → ℝ)
    (hp : (generalData b).LawsIn places p) : ∃ V, (generalData b).CountsOn places p V :=
  countsOn_exists_noWays (generalSound b) p hp

theorem generalLowAfter_false (b : ℝ) (W : Sit Unit Room → ℝ) :
    (generalData b).lowAfter generalCounts W
      (⟨(), true⟩ : Σ _i, Room _i) [] false = 7 / 8 + (1 / 8) * W away := by
  rw [lowAfter_home, generalPower_counts, generalDisc_false, generalStay_false]
  norm_num [generalNumbers, away]

theorem generalLowAfter_true (b : ℝ) (W : Sit Unit Room → ℝ) :
    (generalData b).lowAfter generalCounts W
      (⟨(), true⟩ : Σ _i, Room _i) [] true = 1 / 8 + (7 / 8) * W home := by
  rw [lowAfter_home, generalPower_counts, generalDisc_true, generalStay_true]
  norm_num [generalNumbers, home]

theorem generalRule_eq {b : ℝ} {W : Sit Unit Room → ℝ}
    (hhome : 0 < W home) (haway : 0 < W away) (a : Bool) :
    (generalData b).ruleOf W home a = (W [⟨(), a⟩]) ^ (-b) /
      (W home ^ (-b) + W away ^ (-b)) := by
  have h := rule_home (m := generalNumbers b) (d := generalDuration) (y := ∅)
    (aim := fun _ => 0) (e := 1) (v := 1) hhome haway a
  norm_num [generalNumbers] at h
  exact h

/-- The exact sum over the robot menu appearing in `rule_step_lt`. -/
noncomputable def generalMoveStep (b : ℝ) (W : Sit Unit Room → ℝ) : ℝ :=
  ∑ a ∈ ((generalData b).base.model ()).robotMenu true,
    (generalData b).ruleOf W home a *
      (generalData b).lowAfter generalCounts W (⟨(), true⟩ : Σ _i, Room _i) [] a

/-- The actual menu sum is the uniform abstract mean. -/
theorem generalMoveStep_eq_mean {b : ℝ} {W : Sit Unit Room → ℝ}
    (hhome : 0 < W home) (haway : 0 < W away) :
    generalMoveStep b W = mean b 1 familyQ (generalLanding W) := by
  rw [generalMoveStep]
  change (∑ a : Bool, (generalData b).ruleOf W home a *
    (generalData b).lowAfter generalCounts W (⟨(), true⟩ : Σ _i, Room _i) [] a) = _
  rw [mean]
  simp only [Fintype.sum_bool]
  rw [generalRule_eq hhome haway false, generalRule_eq hhome haway true,
    generalLowAfter_false, generalLowAfter_true]
  have hden : 0 < W home ^ (-b) + W away ^ (-b) :=
    add_pos (Real.rpow_pos_of_pos hhome _) (Real.rpow_pos_of_pos haway _)
  have hfalse : W [⟨(), false⟩] = W away := rfl
  have htrue : W [⟨(), true⟩] = W home := rfl
  rw [hfalse, htrue]
  simp [familyQ, generalLanding]
  field_simp [hden.ne']
  ring

theorem generalLanding_initial (b : ℝ) :
    generalLanding (generalInitialW b) = familyX b := by
  funext a
  cases a <;> rfl

theorem generalLanding_primed (b : ℝ) :
    generalLanding (generalPrimedW b) = familyX' b := by
  funext a
  cases a <;> rfl

theorem generalInitial_pos {b : ℝ} (hb : 0 < b) :
    ∀ s ∈ places, 0 < generalInitialW b s := by
  intro s hs
  rcases eq_or hs with rfl | rfl
  · simpa [generalInitialW, home, vals] using inv_pos.2 (scale_pos hb)
  · norm_num [generalInitialW, away, vals]

theorem generalPrimed_pos {b : ℝ} (hb : 0 < b) :
    ∀ s ∈ places, 0 < generalPrimedW b s := by
  intro s hs
  rcases eq_or hs with rfl | rfl <;>
    simpa [generalPrimedW, home, away, vals] using inv_pos.2 (scale_pos hb)

/-- The actual room move step strictly reverses the ratio inequality for every `0 < b < 1`. -/
theorem generalMoveStep_ratio_counterexample {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (∀ s ∈ places, generalPrimedW b s ≤ 2 * generalInitialW b s) ∧
      2 * generalMoveStep b (generalInitialW b) < generalMoveStep b (generalPrimedW b) := by
  have hih : 0 < generalInitialW b home := generalInitial_pos hb home home_mem
  have hia : 0 < generalInitialW b away := generalInitial_pos hb away away_mem
  have hph : 0 < generalPrimedW b home := generalPrimed_pos hb home home_mem
  have hpa : 0 < generalPrimedW b away := generalPrimed_pos hb away away_mem
  have hmean := mean_ratio_counterexample hb hb1
  constructor
  · intro s hs
    rcases eq_or hs with rfl | rfl
    · simpa [generalPrimedW, generalInitialW, familyX', familyX, home, vals] using hmean.1 true
    · simpa [generalPrimedW, generalInitialW, familyX', familyX, away, vals] using hmean.1 false
  · rw [generalMoveStep_eq_mean hih hia, generalMoveStep_eq_mean hph hpa,
      generalLanding_initial, generalLanding_primed]
    exact hmean.2

/-- All the non-`SameTime` hypotheses of `rule_step_lt` hold for every `0 < β < η`
in this family, including counts existence for every policy, but its conclusion is false.
This obstructs the local comparison proof; it is not a counterexample to uniqueness. -/
theorem rule_step_lt_timeRuns_counterexample_of_strict_beta {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (generalData b).Sound ∧ (generalData b).StaysIn places ∧ (generalData b).TimeRuns places ∧
      (generalData b).NoHand places ∧ (generalData b).base.HandLaw ∧
      0 < (generalNumbers b).β ∧ (generalNumbers b).β < (generalNumbers b).η ∧
      0 < (generalNumbers b).η ∧
      (∀ s ∈ places, (generalData b).Moves s → ((generalData b).base.menuAt s).Nonempty) ∧
      (∀ p, (generalData b).LawsIn places p → ∃ V, (generalData b).CountsOn places p V) ∧
      (∀ s ∈ places, 0 < generalInitialW b s) ∧ (∀ s ∈ places, 0 < generalPrimedW b s) ∧
      (generalData b).powerOf generalCounts home = (generalData b).powerOf generalCounts home ∧
      1 < (2 : ℝ) ∧ (∀ s ∈ places, generalPrimedW b s ≤ 2 * generalInitialW b s) ∧
      ¬(generalData b).SameTime places ∧
      ¬(generalMoveStep b (generalPrimedW b) < 2 * generalMoveStep b (generalInitialW b)) := by
  have hratio := generalMoveStep_ratio_counterexample hb hb1
  refine ⟨generalSound b, staysIn, generalTimeRuns b, generalNoHand b, handLaw,
    by simpa [generalNumbers] using hb, by simpa [generalNumbers] using hb1,
    by norm_num [generalNumbers],
    fun _ hs hm => menu hs hm, generalCountsOn_exists b,
    generalInitial_pos hb, generalPrimed_pos hb, rfl, by norm_num,
    hratio.1, generalNot_sameTime b, by linarith [hratio.2]⟩

/-- The comparison family is nonvacuous: every model also has a consistent policy. -/
theorem general_steady_exists {b : ℝ} (_hb : 0 < b) (_hb1 : b < 1) :
    ∃ p V W, (generalData b).LawsIn places p ∧ (generalData b).Steady places p V W := by
  apply steady_exists handLaw (generalSound b) staysIn (generalTimeRuns b)
  · intro s hs hm
    exact menu hs hm
  · exact generalCountsOn_exists b

end RoomCase

end SafeAgents.OpenHier.StrictDiscountGeneral
