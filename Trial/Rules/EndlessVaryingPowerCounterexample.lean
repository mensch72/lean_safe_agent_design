import Trial.Rules.EndlessRoomDifferent

/-!
# A varying-power room with two steady policies

The room has one unit waypoint to the edge. Thus its home goal count is two and its edge goal
count is one. With the metric parameters below, the present-power factors are respectively
`1/2` and `1`. The scalar fixed-point equation has three positive roots; we formalize two of
them and their different steady policies.
-/

namespace SafeAgents.OpenHier.VaryingPowerCounterexample

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessRoomDifferent

/-- The metric parameters: `ζ = ξ = η = 1`, `β = 2`, and all scales/rates one. -/
noncomputable abbrev metric : MetricPar := ⟨1, 1, 1, 2, 1, 1, 1⟩

/-- Every move has discount `13/16`. -/
noncomputable abbrev duration : Bool → ℝ := fun _ => Real.log (16 / 13)

/-- One direct-to-edge waypoint, with unit weight. -/
noncomputable abbrev waypoint : Finset (Option Unit × Bool) := {(none, false)}

/-- The aim duration is zero, so its discounted expectation is one. -/
noncomputable abbrev aim : Bool → Meas ℝ ℝ := fun _ => Meas.pure 0

/-- The two-situation varying-power model. -/
noncomputable abbrev data : OpenHier Unit Unit Bool Unit Room :=
  roomData metric duration waypoint aim 1 (15 / 2)

/-- The forced goal counts: two at home and one at the edge. -/
noncomputable abbrev counts : Unit → Sit Unit Room → ℝ := fun _ => vals 1 2

/-- A policy with the same two weights in every situation. -/
def policy (pt pf : ℝ) : Sit Unit Room → Bool → ℝ :=
  fun _ a => if a then pt else pf

/-- The discount of a move. -/
theorem disc_move : expFactor 1 (Real.log (16 / 13)) = 13 / 16 := by
  rw [expFactor, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The discounted length of a move. -/
theorem stay_move : stayExp 1 (Real.log (16 / 13)) = 3 / 16 := by
  rw [stayExp, disc_move]
  norm_num

/-- The home count forces unit power. -/
theorem power_home : data.powerOf counts home = 1 := by
  rw [powerOf_eq one_ne_zero]
  norm_num [data, metric, counts, home, vals, Real.logb_self_eq_one one_lt_two]

/-- The home present-power factor is one half. -/
theorem power_factor :
    (2 : ℝ) ^ (-(metric.η * data.powerOf counts home)) = 1 / 2 := by
  rw [power_home]
  norm_num [metric, Real.rpow_neg, Real.rpow_one]

/-- The rule is inverse-square weighting of the home and edge values. -/
theorem rule_eq {W : Sit Unit Room → ℝ} (h1 : 0 < W home) (h2 : W away = 15 / 2) :
    data.ruleOf W home true = (15 / 2) ^ 2 / ((15 / 2) ^ 2 + W home ^ 2) ∧
      data.ruleOf W home false = W home ^ 2 / ((15 / 2) ^ 2 + W home ^ 2) := by
  have p1 : ∀ x : ℝ, 0 < x → x ^ (-((2 : ℝ) / 1)) = (x ^ 2)⁻¹ := fun x hx => by
    rw [div_one, Real.rpow_neg hx.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h3 : 0 < (15 / 2 : ℝ) ^ 2 + W home ^ 2 := by positivity
  have h4 : 0 < W away := by rw [h2]; norm_num
  have e1 : data.ruleOf W home true = _ := rule_home h1 h4 true
  have e2 : data.ruleOf W home false = _ := rule_home h1 h4 false
  constructor
  · rw [e1]
    show W home ^ (-((2 : ℝ) / 1)) /
        (W home ^ (-((2 : ℝ) / 1)) + W away ^ (-((2 : ℝ) / 1))) = _
    rw [h2, p1 _ h1, p1 _ (by norm_num : (0 : ℝ) < 15 / 2)]
    field_simp
  · rw [e2]
    show W away ^ (-((2 : ℝ) / 1)) /
        (W home ^ (-((2 : ℝ) / 1)) + W away ^ (-((2 : ℝ) / 1))) = _
    rw [h2, p1 _ h1, p1 _ (by norm_num : (0 : ℝ) < 15 / 2)]
    field_simp

/-- The low-value recursion with the forced home power factor. -/
theorem lowStep_eq (p : Sit Unit Room → Bool → ℝ) (w : ℝ) :
    lowStepRoom metric duration waypoint aim 1 (15 / 2) p counts w =
      p home true * ((1 / 2) * (3 / 16) + (13 / 16) * w) +
        p home false * ((1 / 2) * (3 / 16) + (13 / 16) * (15 / 2)) := by
  unfold lowStepRoom
  rw [power_home]
  norm_num [metric, duration, disc_move, stay_move, Real.rpow_neg, Real.rpow_one]

/-- The single waypoint contributes one when the policy is normalized. -/
theorem goalsAdd_eq (p : Sit Unit Room → Bool → ℝ)
    (hsum : p home false + p home true = 1) :
    goalsAdd metric duration waypoint aim 1 (15 / 2) p (vals 1 2) = 1 := by
  simp [goalsAdd, waypoint, wayTerm, roomData, oneModel, room, WayModel.wayW,
    termReal, expFactor] at *
  simpa [home, add_comm, vals] using hsum

/-- A normalized policy with the rule weights and a solution of the scalar recursion is steady. -/
theorem steady_of_weights {p : Sit Unit Room → Bool → ℝ} {w pt pf : ℝ}
    (hw : 0 < w) (hpt : p home true = pt) (hpf : p home false = pf)
    (hsum : pf + pt = 1)
    (hrulet : pt = (15 / 2) ^ 2 / ((15 / 2) ^ 2 + w ^ 2))
    (hrulef : pf = w ^ 2 / ((15 / 2) ^ 2 + w ^ 2))
    (hlow : w = pt * ((1 / 2) * (3 / 16) + (13 / 16) * w) +
      pf * ((1 / 2) * (3 / 16) + (13 / 16) * (15 / 2))) :
    data.Steady places p counts (vals (15 / 2) w) := by
  have hpos : 0 < (vals (15 / 2) w) home := by simpa [home, vals] using hw
  have hedge : (vals (15 / 2) w) away = 15 / 2 := by rfl
  have hrule := rule_eq hpos hedge
  have hrule' :
      data.ruleOf (vals (15 / 2) w) home true =
          (15 / 2) ^ 2 / ((15 / 2) ^ 2 + w ^ 2) ∧
        data.ruleOf (vals (15 / 2) w) home false =
          w ^ 2 / ((15 / 2) ^ 2 + w ^ 2) := by
    simpa [home, away, vals] using hrule
  refine steady_mk (m := metric) (d := duration) (y := waypoint) (aim := aim)
    (e := 1) (v := 15 / 2) (p := p) (c := 2) (w := w)
    (by norm_num) (by norm_num) (by norm_num) hw ?_ ?_ ?_
  · rw [goalsAdd_eq p (by rw [hpf, hpt]; exact hsum)]
    norm_num
  · rw [lowStep_eq, hpt, hpf]
    exact hlow
  · intro a
    cases a
    · rw [hpf, hrule'.2]
      exact hrulef
    · rw [hpt, hrule'.1]
      exact hrulet

/-- The edge count forces zero power, unlike the home count. -/
theorem power_edge : data.powerOf counts away = 0 := by
  rw [powerOf_eq one_ne_zero]
  norm_num [data, metric, counts, away, vals]

/-- The model genuinely has situation-dependent power. -/
theorem power_varies : data.powerOf counts home ≠ data.powerOf counts away := by
  rw [power_home, power_edge]
  norm_num

/-- The first explicit steady solution. -/
theorem first_steady :
    data.Steady places (policy (64 / 65) (1 / 65)) counts (vals (15 / 2) (15 / 16)) := by
  refine steady_of_weights (w := 15 / 16) (pt := 64 / 65) (pf := 1 / 65)
    (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The second explicit steady solution. -/
theorem second_steady :
    data.Steady places (policy (25 / 26) (1 / 26)) counts (vals (15 / 2) (3 / 2)) := by
  refine steady_of_weights (w := 3 / 2) (pt := 25 / 26) (pf := 1 / 26)
    (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Two different steady policies, with two different long-term values. -/
theorem two_steady_policies_and_values :
    ∃ p p' W W', data.Steady places p counts W ∧ data.Steady places p' counts W' ∧
      p home true ≠ p' home true ∧ W home ≠ W' home := by
  refine ⟨policy (64 / 65) (1 / 65), policy (25 / 26) (1 / 26),
    vals (15 / 2) (15 / 16), vals (15 / 2) (3 / 2), first_steady, second_steady, ?_, ?_⟩
  · norm_num [policy]
  · norm_num [home, vals]

end SafeAgents.OpenHier.VaryingPowerCounterexample
