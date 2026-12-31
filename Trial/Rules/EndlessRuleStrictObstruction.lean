import Trial.Rules.EndlessRuleObstruction

/-!
# The equal-duration comparison also fails when `β < η`

The rational example in `EndlessRuleObstruction` has a strict failure at exponent one.
The same values give a strict failure at exponent `1 / 2`; in particular, replacing
`β ≤ η` by `β < η` does not make the local ratio argument valid under `TimeRuns`.
-/

namespace SafeAgents.OpenHier.StrictDiscountObstruction

open Hierarchy Constrained

/-- The negative one-half power of a nonnegative square. -/
theorem rpow_neg_half_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (2 : ℕ)) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
  rw [show -(1 / 2 : ℝ) = -((2 : ℝ)⁻¹) by norm_num]
  rw [Real.rpow_neg (sq_nonneg x)]
  have h : (x ^ (2 : ℕ)) ^ ((2 : ℕ)⁻¹ : ℝ) = x :=
    Real.pow_rpow_inv_natCast hx (by norm_num : (2 : ℕ) ≠ 0)
  norm_num only [Nat.cast_ofNat] at h ⊢
  rw [h]

/-- The one-step mean at exponent `b`, with action-dependent discounts. -/
noncomputable def discountMean (b r : ℝ) (q x : Bool → ℝ) : ℝ :=
  (∑ a, x a ^ (-b) * (q a * x a + r * (1 - q a))) / ∑ a, x a ^ (-b)

/-- A strict rational counterexample at `b = 1 / 2`, hence at `0 < β < η`. -/
theorem discountMean_ratio_counterexample_half :
    let q : Bool → ℝ := fun a => if a then 9 / 10 else 1 / 10
    let x : Bool → ℝ := fun a => if a then 1 / 100 else 100
    let x' : Bool → ℝ := fun _ => 1 / 100
    (∀ a, x' a ≤ 2 * x a) ∧
      2 * discountMean (1 / 2) 1 q x < discountMean (1 / 2) 1 q x' := by
  dsimp only
  constructor
  · intro a
    cases a <;> norm_num
  · have h100 : (100 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 10 := by
      convert rpow_neg_half_sq 10 (by norm_num) using 1 <;> norm_num
    have h100' : (1 / 100 : ℝ) ^ (-(1 / 2 : ℝ)) = 10 := by
      convert rpow_neg_half_sq (1 / 10) (by norm_num) using 1 <;> norm_num
    norm_num [discountMean, Fintype.sum_bool, h100, h100']

namespace RoomCase

open EndlessRoomDifferent
open SafeAgents.OpenHier.TimeRunsObstruction.RoomCase

/-- Metric parameters with `β = 1`, `η = 2`, and `ωr = 1`. -/
noncomputable abbrev halfNumbers : MetricPar := ⟨2, 1, 2, 1, 1, 1, 1⟩

/-- The same action-dependent-duration room, now with strict `β < η`. -/
noncomputable abbrev halfData : OpenHier Unit Unit Bool Unit EndlessRoomDifferent.Room :=
  roomData halfNumbers duration ∅ (fun _ => 0) 1 1

theorem half_power_counts : halfData.powerOf counts home = 0 := by
  rw [powerOf_eq one_ne_zero]
  simp [counts, home, vals]

theorem half_sound : halfData.Sound :=
  sound zero_le_one two_pos one_pos (fun a => (duration_pos a).le)
    (fun _ _ => le_rfl) le_rfl zero_lt_one

theorem half_timeRuns : halfData.TimeRuns places := timeRuns duration_pos

theorem half_noHand : halfData.NoHand places := noHand_empty

theorem half_not_sameTime : ¬halfData.SameTime places := not_sameTime durations_ne

theorem half_countsOn_exists (p : Sit Unit Room → Bool → ℝ)
    (hp : halfData.LawsIn places p) : ∃ V, halfData.CountsOn places p V :=
  countsOn_exists_noWays half_sound p hp

/-- The low value after leaving, for an arbitrary value function. -/
theorem half_lowAfter_false (W : Sit Unit Room → ℝ) :
    halfData.lowAfter counts W (⟨(), true⟩ : Σ _i, Room _i) [] false =
      9 / 10 + (1 / 10) * W away := by
  rw [lowAfter_home, half_power_counts, disc_false, stay_false]
  norm_num [halfNumbers, away]

/-- The low value after staying, for an arbitrary value function. -/
theorem half_lowAfter_true (W : Sit Unit Room → ℝ) :
    halfData.lowAfter counts W (⟨(), true⟩ : Σ _i, Room _i) [] true =
      1 / 10 + (9 / 10) * W home := by
  rw [lowAfter_home, half_power_counts, disc_true, stay_true]
  norm_num [halfNumbers, home]

/-- At `β / η = 1 / 2`, the room rule uses the negative one-half powers. -/
theorem half_rule_eq {W : Sit Unit Room → ℝ}
    (hhome : 0 < W home) (haway : 0 < W away) (a : Bool) :
    halfData.ruleOf W home a = (W [⟨(), a⟩]) ^ (-(1 / 2 : ℝ)) /
      (W home ^ (-(1 / 2 : ℝ)) + W away ^ (-(1 / 2 : ℝ))) := by
  have h := rule_home (m := halfNumbers) (d := duration) (y := ∅)
    (aim := fun _ => 0) (e := 1) (v := 1) hhome haway a
  norm_num [halfNumbers] at h
  exact h

/-- The exact sum over the robot menu appearing in `rule_step_lt`. -/
noncomputable def halfMoveStep (W : Sit Unit Room → ℝ) : ℝ :=
  ∑ a ∈ (halfData.base.model ()).robotMenu true,
    halfData.ruleOf W home a *
      halfData.lowAfter counts W (⟨(), true⟩ : Σ _i, Room _i) [] a

/-- The actual menu sum is the abstract mean at exponent `1 / 2`. -/
theorem halfMoveStep_eq_discountMean {W : Sit Unit Room → ℝ}
    (hhome : 0 < W home) (haway : 0 < W away) :
    halfMoveStep W = discountMean (1 / 2) 1 discount (landing W) := by
  rw [halfMoveStep]
  change (∑ a : Bool, halfData.ruleOf W home a *
    halfData.lowAfter counts W (⟨(), true⟩ : Σ _i, Room _i) [] a) = _
  rw [discountMean]
  simp only [Fintype.sum_bool]
  rw [half_rule_eq hhome haway false, half_rule_eq hhome haway true,
    half_lowAfter_false, half_lowAfter_true]
  have hden : 0 < W home ^ (-(1 / 2 : ℝ)) + W away ^ (-(1 / 2 : ℝ)) :=
    add_pos (Real.rpow_pos_of_pos hhome _) (Real.rpow_pos_of_pos haway _)
  have hfalse : W [⟨(), false⟩] = W away := rfl
  have htrue : W [⟨(), true⟩] = W home := rfl
  rw [hfalse, htrue]
  simp [discount, landing]
  field_simp [hden.ne']
  ring

/-- The two value functions satisfy the factor bound, but the actual room move step
strictly reverses the ratio inequality already when `β < η`. -/
theorem halfMoveStep_ratio_counterexample :
    (∀ s ∈ places, primedW s ≤ 2 * initialW s) ∧
      2 * halfMoveStep initialW < halfMoveStep primedW := by
  have hih : 0 < initialW home := by norm_num [initialW, home, vals]
  have hia : 0 < initialW away := by norm_num [initialW, away, vals]
  have hph : 0 < primedW home := by norm_num [primedW, home, vals]
  have hpa : 0 < primedW away := by norm_num [primedW, away, vals]
  have hcounter := discountMean_ratio_counterexample_half
  dsimp only at hcounter
  constructor
  · intro s hs
    rcases eq_or hs with rfl | rfl
    · norm_num [primedW, initialW, home, vals]
    · norm_num [primedW, initialW, away, vals]
  · rw [halfMoveStep_eq_discountMean hih hia, halfMoveStep_eq_discountMean hph hpa]
    unfold discount landing
    simpa [initialW, primedW, home, away, vals] using hcounter.2

/-- All the non-`SameTime` hypotheses of `rule_step_lt` hold in this room, including
`0 < β < η` and counts existence for every policy, but its conclusion is false. -/
theorem rule_step_lt_strict_beta_counterexample :
    halfData.Sound ∧ halfData.StaysIn places ∧ halfData.TimeRuns places ∧
      halfData.NoHand places ∧ halfData.base.HandLaw ∧
      0 < halfNumbers.β ∧ halfNumbers.β < halfNumbers.η ∧ 0 < halfNumbers.η ∧
      (∀ s ∈ places, halfData.Moves s → (halfData.base.menuAt s).Nonempty) ∧
      (∀ p, halfData.LawsIn places p → ∃ V, halfData.CountsOn places p V) ∧
      (∀ s ∈ places, 0 < initialW s) ∧ (∀ s ∈ places, 0 < primedW s) ∧
      halfData.powerOf counts home = halfData.powerOf counts home ∧
      1 < (2 : ℝ) ∧ (∀ s ∈ places, primedW s ≤ 2 * initialW s) ∧
      ¬halfData.SameTime places ∧ ¬(halfMoveStep primedW < 2 * halfMoveStep initialW) := by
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
  have hratio := halfMoveStep_ratio_counterexample
  refine ⟨half_sound, staysIn, half_timeRuns, half_noHand, handLaw,
    by norm_num [halfNumbers], by norm_num [halfNumbers], by norm_num [halfNumbers],
    fun _ hs hm => menu hs hm, half_countsOn_exists, hinitial, hprimed, rfl, by norm_num,
    hratio.1, half_not_sameTime, by linarith [hratio.2]⟩

end RoomCase

end SafeAgents.OpenHier.StrictDiscountObstruction
