import Trial.Rules.EndlessRoomRoots

/-!
# Uniqueness in the action-dependent-duration room

The one-room scalar equation also applies to an arbitrary steady solution: its counts and values
only need to be canonical on the two recurrent situations, not on every situation whatsoever.
Consequently the positive-root uniqueness theorem gives uniqueness under `TimeRuns`, without
`SameTime`.
-/

namespace SafeAgents.OpenHier.EndlessRoomDifferent.RoomUnique

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots

variable {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ} {v : ℝ}
variable {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
variable {W : Sit Unit Room → ℝ}

/-- In the no-waypoint room, the count at home is one for every steady solution. -/
theorem counts_home_of_steady
    (h : (roomData m d ∅ aim 1 v).Steady places p V W) : V () home = 1 := by
  have e := (steady_home (m := m) (d := d) (aim := aim) (e := 1) (v := v) h).1
  simpa [goalsAdd] using e

/-- The edge value at `away` is `v` for every steady solution. -/
theorem value_away_of_steady
    (h : (roomData m d ∅ aim 1 v).Steady places p V W) : W away = v := by
  exact h.lows.edge away away_mem (no_hand away_mem) edge_away

/-- On the recurrent situations, an arbitrary steady value function is the canonical two-value
function determined by its value at home. -/
theorem values_eq_vals_of_steady
    (h : (roomData m d ∅ aim 1 v).Steady places p V W) :
    ∀ s ∈ places, W s = vals v (W home) s := by
  intro s hs
  rcases eq_or hs with rfl | rfl
  · rfl
  · exact value_away_of_steady h

/-- The outside value is positive, since it is the positive steady value at `away`. -/
theorem edge_pos_of_steady
    (h : (roomData m d ∅ aim 1 v).Steady places p V W) : 0 < v := by
  rw [← value_away_of_steady h]
  exact h.lows.pos away away_mem

/-- An arbitrary steady solution has the same policy and recurrent values as a canonical steady
solution. Only the equations on `places` are used. -/
theorem steady_canonical_of_steady (hx : m.ξ ≠ 0)
    (h : (roomData m d ∅ aim 1 v).Steady places p V W) :
    (roomData m d ∅ aim 1 v).Steady places p (fun _ => vals 1 1) (vals v (W home)) := by
  have hv : 0 < v := edge_pos_of_steady h
  have hV : V () home = 1 := counts_home_of_steady h
  refine steady_mk_noWays (m := m) (d := d) (aim := aim) (v := v) hv
    (h.lows.pos home home_mem) ?_ ?_
  · have e := (steady_home (m := m) (d := d) (aim := aim) (e := 1) (v := v) h).2
    rw [lowStepRoom_noWays_of_home hx p V (W home) hV] at e
    rw [lowStepRoom_noWays_of_home hx p (fun _ => vals 1 1) (W home) (by simp [home, vals])]
    exact e
  · intro a
    refine (h.rule home home_mem moves_home a).trans ?_
    exact ruleOf_congr staysIn (values_eq_vals_of_steady h) home_mem moves_home a

/-- Every steady solution gives a root of the scalar room equation for its home/outside ratio.
Unlike `RoomRoots.roomEquation_of_steady`, this needs no global canonical form of `V` and `W`. -/
theorem roomEquation_of_steady_on (hx : m.ξ ≠ 0)
    (h : (roomData m d ∅ aim 1 v).Steady places p V W) :
    roomEquation (m.β / m.η) (roomA m d) (roomC m d v) (roomD m d v) (W home / v) = 0 := by
  have hv : 0 < v := edge_pos_of_steady h
  have hu : 0 < W home / v := div_pos (h.lows.pos home home_mem) hv
  have hmul : W home / v * v = W home := by field_simp [hv.ne']
  have hc : (roomData m d ∅ aim 1 v).Steady places p (fun _ => vals 1 1)
      (vals v ((W home / v) * v)) := by
    rw [hmul]
    exact steady_canonical_of_steady hx h
  exact roomEquation_of_steady (m := m) (d := d) (aim := aim) (p := p) hx hu hv hc

/-- Every steady solution gives a root of the normalized scalar room equation. -/
theorem normalizedRoomEquation_of_steady_on (hx : m.ξ ≠ 0)
    (h : (roomData m d ∅ aim 1 v).Steady places p V W) :
    normalizedRoomEquation (m.β / m.η) (roomA m d) (roomC m d v) (roomD m d v)
      (W home / v) = 0 := by
  have hv : 0 < v := edge_pos_of_steady h
  have hu : 0 < W home / v := div_pos (h.lows.pos home home_mem) hv
  have e := roomEquation_of_steady_on hx h
  rw [roomEquation_eq_mul_normalized hu] at e
  exact (mul_eq_zero.mp e).resolve_left (Real.rpow_pos_of_pos hu _).ne'

/-- The coefficient `A` is nonnegative when the robot's discount rate and durations are positive. -/
theorem roomA_nonneg_of_positive {m : MetricPar} {d : Bool → ℝ}
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) : 0 ≤ roomA m d := by
  unfold roomA
  have e : expFactor m.ωr (d true) ≤ 1 := expFactor_le_one hr.le (hd true).le
  linarith

/-- The coefficient `C` is positive when the robot's discount rate, the staying duration and the
outside value are positive. -/
theorem roomC_pos_of_positive {m : MetricPar} {d : Bool → ℝ} {v : ℝ}
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) (hv : 0 < v) : 0 < roomC m d v := by
  unfold roomC
  apply div_pos _ hv
  unfold stayExp
  apply div_pos _ hr
  apply sub_pos.2
  rw [expFactor, Real.exp_lt_one_iff]
  have e : 0 < m.ωr * d true := mul_pos hr (hd true)
  linarith

/-- Any two steady policies in the no-waypoint room agree wherever the robot chooses. This uses
positive durations and `0 ≤ β ≤ η`, but not `SameTime`. -/
theorem steady_policy_unique_on (hx : m.ξ ≠ 0) (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η)
    (hη : 0 < m.η) (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a)
    {p' : Sit Unit Room → Bool → ℝ} {V' : Unit → Sit Unit Room → ℝ} {W' : Sit Unit Room → ℝ}
    (h : (roomData m d ∅ aim 1 v).Steady places p V W)
    (h' : (roomData m d ∅ aim 1 v).Steady places p' V' W') :
    ∀ s ∈ places, (roomData m d ∅ aim 1 v).Moves s → ∀ a, p s a = p' s a := by
  have hv : 0 < v := edge_pos_of_steady h
  have hu : 0 < W home / v := div_pos (h.lows.pos home home_mem) hv
  have hu' : 0 < W' home / v := div_pos (h'.lows.pos home home_mem) hv
  have hb0 : 0 ≤ m.β / m.η := div_nonneg hβ0 hη.le
  have hb1 : m.β / m.η ≤ 1 := (div_le_one hη).2 hβη
  have hA : 0 ≤ roomA m d := roomA_nonneg_of_positive hr hd
  have hC : 0 < roomC m d v := roomC_pos_of_positive hr hd hv
  have hroot := normalizedRoomEquation_of_steady_on hx h
  have hroot' := normalizedRoomEquation_of_steady_on hx h'
  have hu_eq : W home / v = W' home / v :=
    normalizedRoomEquation_root_unique hb0 hb1 hA hC hu hu' hroot hroot'
  have hWhome : W home = W' home := by
    field_simp [hv.ne'] at hu_eq
    exact hu_eq
  have hW : ∀ s ∈ places, W s = W' s := by
    intro s hs
    calc
      W s = vals v (W home) s := values_eq_vals_of_steady h s hs
      _ = vals v (W' home) s := by rw [hWhome]
      _ = W' s := (values_eq_vals_of_steady h' s hs).symm
  intro s hs hm a
  calc
    p s a = (roomData m d ∅ aim 1 v).ruleOf W s a := h.rule s hs hm a
    _ = (roomData m d ∅ aim 1 v).ruleOf W' s a := ruleOf_congr staysIn hW hs hm a
    _ = p' s a := (h'.rule s hs hm a).symm

/-- **Exactly one consistent policy in the action-dependent-duration room.** Positive durations
give `TimeRuns`; no `SameTime` assumption is needed. All the other hypotheses needed by
`steady_exists` are proved by the existing one-room infrastructure. -/
theorem steady_exactly_one_of_positiveDurations (hx : m.ξ ≠ 0) (hp₀ : 0 ≤ m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η)
    (hd : ∀ a, 0 < d a) (ha : ∀ a, Meas.NonNeg (aim a)) (hv : 0 < v) :
    ∃ p V W, (roomData m d ∅ aim 1 v).LawsIn places p ∧
      (roomData m d ∅ aim 1 v).Steady places p V W ∧
      ∀ p' V' W', (roomData m d ∅ aim 1 v).Steady places p' V' W' →
        ∀ s ∈ places, (roomData m d ∅ aim 1 v).Moves s → ∀ a, p' s a = p s a := by
  have hS : (roomData m d ∅ aim 1 v).Sound :=
    sound hp₀ hζ hr (fun a => (hd a).le) ha le_rfl hv
  have hF : (roomData m d ∅ aim 1 v).StaysIn places := staysIn
  have hT : (roomData m d ∅ aim 1 v).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (roomData m d ∅ aim 1 v).Moves s →
      ((roomData m d ∅ aim 1 v).base.menuAt s).Nonempty :=
    fun _ hs hs' => menu hs hs'
  have hV : ∀ q, (roomData m d ∅ aim 1 v).LawsIn places q →
      ∃ U, (roomData m d ∅ aim 1 v).CountsOn places q U :=
    fun _ hq => countsOn_exists_noWays hS _ hq
  obtain ⟨q, U, Z, hq, h⟩ := steady_exists handLaw hS hF hT hm hV
  refine ⟨q, U, Z, hq, h, fun p' V' W' h' => ?_⟩
  exact steady_policy_unique_on hx hβ0 hβη hη hr hd h' h

/-- Metric parameters at the critical boundary `β = η = 1`. -/
noncomputable abbrev numericMetric : MetricPar := ⟨1, 1, 1, 1, 1, 1, 1⟩

/-- Staying takes one time unit and leaving takes two. -/
noncomputable def numericDuration : Bool → ℝ
  | true => 1
  | false => 2

/-- The aim laws are point masses at zero. -/
noncomputable def numericAim : Bool → Meas ℝ ℝ := fun _ => Meas.pure 0

/-- A concrete action-dependent-duration room in the open case `0 < β ≤ η`. -/
noncomputable abbrev numericRoom : OpenHier Unit Unit Bool Unit Room :=
  roomData numericMetric numericDuration ∅ numericAim 1 1

/-- **The open case is non-vacuous, including `β = η`, and uniqueness holds without `SameTime`.**
This packages all the hypotheses requested in the question and the exactly-one conclusion for an
explicit room whose two actions have different positive durations. -/
theorem numericRoom_open_case :
    0 < numericMetric.β ∧ numericMetric.β ≤ numericMetric.η ∧
    numericRoom.base.HandLaw ∧ numericRoom.Sound ∧ numericRoom.StaysIn places ∧
    numericRoom.TimeRuns places ∧ numericRoom.NoHand places ∧ ¬numericRoom.SameTime places ∧
    (∀ s ∈ places, numericRoom.Moves s → (numericRoom.base.menuAt s).Nonempty) ∧
    (∀ q, numericRoom.LawsIn places q → ∃ V, numericRoom.CountsOn places q V) ∧
    ∃ p V W, numericRoom.LawsIn places p ∧ numericRoom.Steady places p V W ∧
      ∀ p' V' W', numericRoom.Steady places p' V' W' →
        ∀ s ∈ places, numericRoom.Moves s → ∀ a, p' s a = p s a := by
  have hx : numericMetric.ξ ≠ 0 := by norm_num [numericMetric]
  have hp₀ : 0 ≤ numericMetric.p₀ := by norm_num [numericMetric]
  have hζ : 0 < numericMetric.ζ := by norm_num [numericMetric]
  have hr : 0 < numericMetric.ωr := by norm_num [numericMetric]
  have hβpos : 0 < numericMetric.β := by norm_num [numericMetric]
  have hβ0 : 0 ≤ numericMetric.β := hβpos.le
  have hβη : numericMetric.β ≤ numericMetric.η := by norm_num [numericMetric]
  have hη : 0 < numericMetric.η := by norm_num [numericMetric]
  have hd : ∀ a, 0 < numericDuration a := by
    intro a
    cases a <;> norm_num [numericDuration]
  have ha : ∀ a, Meas.NonNeg (numericAim a) := by
    intro a
    simpa [numericAim] using (Meas.isProb_pure (0 : ℝ)).1
  have hS : numericRoom.Sound :=
    sound hp₀ hζ hr (fun a => (hd a).le) ha le_rfl zero_lt_one
  have hT : numericRoom.TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, numericRoom.Moves s → (numericRoom.base.menuAt s).Nonempty :=
    fun _ hs hs' => menu hs hs'
  have hV : ∀ q, numericRoom.LawsIn places q → ∃ V, numericRoom.CountsOn places q V :=
    fun _ hq => countsOn_exists_noWays hS _ hq
  refine ⟨hβpos, hβη, handLaw, hS, staysIn, hT, noHand_empty, ?_, hm, hV, ?_⟩
  · exact not_sameTime (by norm_num [numericDuration])
  · exact steady_exactly_one_of_positiveDurations hx hp₀ hζ hr hβ0 hβη hη hd ha zero_lt_one

end SafeAgents.OpenHier.EndlessRoomDifferent.RoomUnique
