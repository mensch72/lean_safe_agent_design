import Trial.Rules.EndlessRoomDifferent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# The scalar fixed-point equation for the action-dependent-duration room

This file connects the abstract steady policies of `EndlessRoomDifferent` with the
one-dimensional equation `roomEquation`.  The variable `u` is the ratio of the value in the room
to the value outside.
-/

namespace SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots

open Hierarchy Constrained
open Filter Topology Set
open SafeAgents.OpenHier.EndlessRoomDifferent

/-- The two rule probabilities, written in terms of the ratio `u = w / v`. -/
theorem rule_ratio_algebra {b u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u * v) ^ (-b) / ((u * v) ^ (-b) + v ^ (-b)) = 1 / (1 + u ^ b) ∧
      v ^ (-b) / ((u * v) ^ (-b) + v ^ (-b)) = u ^ b / (1 + u ^ b) := by
  have hub : 0 < u ^ b := Real.rpow_pos_of_pos hu _
  have hvb : 0 < v ^ (-b) := Real.rpow_pos_of_pos hv _
  have hub' : 0 < u ^ (-b) := Real.rpow_pos_of_pos hu _
  have hneg : u ^ (-b) = (u ^ b)⁻¹ := by
    rw [Real.rpow_neg hu.le]
  rw [Real.mul_rpow hu.le hv.le, hneg]
  constructor
  · field_simp
  · field_simp

/-- The rule in the room as a function of the ratio `u = w / v`. -/
theorem rule_home_ratio {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ}
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (roomData m d ∅ aim 1 v).ruleOf (vals v (u * v)) home true =
        1 / (1 + u ^ (m.β / m.η)) ∧
      (roomData m d ∅ aim 1 v).ruleOf (vals v (u * v)) home false =
        u ^ (m.β / m.η) / (1 + u ^ (m.β / m.η)) := by
  have h1 : 0 < vals v (u * v) home := by
    simpa [home, vals] using mul_pos hu hv
  have h2 : 0 < vals v (u * v) away := by
    simpa [away, vals] using hv
  have ht := rule_home (m := m) (d := d) (y := ∅) (aim := aim) (e := 1) (v := v)
    h1 h2 true
  have hf := rule_home (m := m) (d := d) (y := ∅) (aim := aim) (e := 1) (v := v)
    h1 h2 false
  rw [ht, hf]
  simpa [home, away, vals] using rule_ratio_algebra (b := m.β / m.η) hu hv

/-- The coefficient of `u` in the room equation. -/
noncomputable def roomA (m : MetricPar) (d : Bool → ℝ) : ℝ :=
  1 - expFactor m.ωr (d true)

/-- The constant term of the room equation, before subtraction. -/
noncomputable def roomC (m : MetricPar) (d : Bool → ℝ) (v : ℝ) : ℝ :=
  stayExp m.ωr (d true) / v

/-- The coefficient of `u ^ b` in the room equation, before subtraction. -/
noncomputable def roomD (m : MetricPar) (d : Bool → ℝ) (v : ℝ) : ℝ :=
  stayExp m.ωr (d false) / v + expFactor m.ωr (d false)

/-- A positive root of the scalar equation gives a consistent policy in the room. -/
theorem steady_of_roomEquation {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ}
    {u v : ℝ} (hx : m.ξ ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (hroot : roomEquation (m.β / m.η) (roomA m d) (roomC m d v) (roomD m d v) u = 0) :
    (roomData m d ∅ aim 1 v).Steady places
      ((roomData m d ∅ aim 1 v).ruleOf (vals v (u * v)))
      (fun _ => vals 1 1) (vals v (u * v)) := by
  refine steady_mk_noWays (m := m) (d := d) (aim := aim) (v := v) hv (mul_pos hu hv) ?_
    (fun _ => rfl)
  rw [lowStepRoom_noWays hx]
  obtain ⟨ht, hf⟩ := rule_home_ratio (m := m) (d := d) (aim := aim) hu hv
  rw [ht, hf]
  have hpow : u ^ (m.β / m.η + 1) = u ^ (m.β / m.η) * u := by
    rw [Real.rpow_add hu, Real.rpow_one]
  unfold roomEquation roomA roomC roomD at hroot
  rw [hpow] at hroot
  field_simp [hv.ne'] at hroot ⊢
  linear_combination hroot

/-- At large positive `u`, the normalized room equation tends to infinity when `b > 0`. -/
theorem normalizedRoomEquation_tendsto_atTop {b A C D : ℝ} (hb : 0 < b) (hA : 0 ≤ A) :
    Tendsto (normalizedRoomEquation b A C D) atTop atTop := by
  have hpow : Tendsto (fun u : ℝ => u ^ (-b)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hb
  have hC : Tendsto (fun u : ℝ => C * u ^ (-b)) atTop (𝓝 0) := by
    convert hpow.const_mul C using 1 <;> simp
  have hbase : Tendsto (fun u : ℝ => u - D) atTop atTop := by
    have h := tendsto_id.atTop_add (tendsto_const_nhds (x := -D))
    simpa [sub_eq_add_neg] using h
  have hlow : Tendsto (fun u : ℝ => u - D - C * u ^ (-b)) atTop atTop := by
    have h := hbase.atTop_add hC.neg
    simpa [sub_eq_add_neg] using h
  apply tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  unfold normalizedRoomEquation
  have hAu : 0 ≤ A * u ^ (1 - b) :=
    mul_nonneg hA (Real.rpow_nonneg hu.le _)
  linarith

/-- At zero from the right, the normalized room equation tends to minus infinity when
`0 < b ≤ 1`, `A ≥ 0` and `C > 0`. -/
theorem normalizedRoomEquation_tendsto_atBot {b A C D : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hA : 0 ≤ A) (hC : 0 < C) :
    Tendsto (normalizedRoomEquation b A C D) (𝓝[>] 0) atBot := by
  have hpow : Tendsto (fun u : ℝ => u ^ (-b)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hb)
  have hneg : Tendsto (fun u : ℝ => (-C) * u ^ (-b)) (𝓝[>] 0) atBot :=
    hpow.const_mul_atTop_of_neg (neg_lt_zero.2 hC)
  have hupper : Tendsto (fun u : ℝ => (1 + A - D) - C * u ^ (-b)) (𝓝[>] 0) atBot := by
    have h := hneg.atBot_add (tendsto_const_nhds (x := 1 + A - D))
    simpa only [neg_mul, sub_eq_add_neg, add_comm] using h
  apply tendsto_atBot_mono' (𝓝[>] 0) ?_ hupper
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  rcases hu with ⟨hu0, hu1⟩
  unfold normalizedRoomEquation
  have hpowle : u ^ (1 - b) ≤ 1 :=
    Real.rpow_le_one hu0.le hu1 (sub_nonneg.2 hb1)
  have hApow : A * u ^ (1 - b) ≤ A * 1 :=
    mul_le_mul_of_nonneg_left hpowle hA
  linarith

/-- The normalized room equation is continuous on positive reals. -/
theorem normalizedRoomEquation_continuousOn (b A C D : ℝ) :
    ContinuousOn (normalizedRoomEquation b A C D) (Ioi 0) := by
  have h1 : ContinuousOn (fun u : ℝ => u ^ (1 - b)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hu => Or.inl hu.ne'
  have h2 : ContinuousOn (fun u : ℝ => u ^ (-b)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hu => Or.inl hu.ne'
  unfold normalizedRoomEquation
  exact ((continuousOn_id.add (continuousOn_const.mul h1)).sub continuousOn_const).sub
    (continuousOn_const.mul h2)

/-- For `0 < b ≤ 1`, `A ≥ 0` and `C > 0`, the normalized room equation has a positive root. -/
theorem normalizedRoomEquation_exists_root {b A C D : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hA : 0 ≤ A) (hC : 0 < C) :
    ∃ u : ℝ, 0 < u ∧ normalizedRoomEquation b A C D u = 0 := by
  have hsub0 : 𝓝[>] (0 : ℝ) ≤ 𝓟 (Ioi 0) := le_principal_iff.2 self_mem_nhdsWithin
  have hsubtop : atTop ≤ 𝓟 (Ioi (0 : ℝ)) := le_principal_iff.2 (Ioi_mem_atTop 0)
  have himage := isPreconnected_Ioi.intermediate_value_Iii hsub0 hsubtop
    (normalizedRoomEquation_continuousOn b A C D)
    (normalizedRoomEquation_tendsto_atBot hb hb1 hA hC)
    (normalizedRoomEquation_tendsto_atTop hb hA)
  rcases himage (mem_univ (0 : ℝ)) with ⟨u, hu, hroot⟩
  exact ⟨u, hu, hroot⟩

/-- Every canonical steady policy gives a root of the scalar room equation. -/
theorem roomEquation_of_steady {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ}
    {p : Sit Unit Room → Bool → ℝ} {u v : ℝ} (hx : m.ξ ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (h : (roomData m d ∅ aim 1 v).Steady places p (fun _ => vals 1 1) (vals v (u * v))) :
    roomEquation (m.β / m.η) (roomA m d) (roomC m d v) (roomD m d v) u = 0 := by
  obtain ⟨_, e2⟩ := steady_home (m := m) (d := d) (y := ∅) (aim := aim) (e := 1) (v := v) h
  have e2' : u * v = lowStepRoom m d ∅ aim 1 v p (fun _ => vals 1 1) (u * v) := by
    simpa only [home, vals] using e2
  rw [lowStepRoom_noWays hx] at e2'
  have ht := h.rule home home_mem moves_home true
  have hf := h.rule home home_mem moves_home false
  obtain ⟨hrT, hrF⟩ := rule_home_ratio (m := m) (d := d) (aim := aim) hu hv
  rw [ht, hf, hrT, hrF] at e2'
  have hpow : u ^ (m.β / m.η + 1) = u ^ (m.β / m.η) * u := by
    rw [Real.rpow_add hu, Real.rpow_one]
  unfold roomEquation roomA roomC roomD
  rw [hpow]
  field_simp [hv.ne'] at e2' ⊢
  linear_combination e2'

/-- The no-waypoint recursion only needs the count in the room to be one. -/
theorem lowStepRoom_noWays_of_home {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ}
    {v : ℝ} (hx : m.ξ ≠ 0) (p : Sit Unit Room → Bool → ℝ)
    (V : Unit → Sit Unit Room → ℝ) (w : ℝ) (hV : V () home = 1) :
    lowStepRoom m d ∅ aim 1 v p V w =
      p home true * (stayExp m.ωr (d true) + expFactor m.ωr (d true) * w) +
        p home false * (stayExp m.ωr (d false) + expFactor m.ωr (d false) * v) := by
  unfold lowStepRoom
  rw [powerOf_eq hx]
  have h1 : V () [⟨(), true⟩] = 1 := hV
  simp [home, h1]

end SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots
