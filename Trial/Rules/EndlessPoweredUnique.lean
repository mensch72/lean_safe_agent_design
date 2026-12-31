import Trial.Rules.EndlessPoweredChain

/-!
# Backward uniqueness for the one-way chain with fixed situation-dependent power

The goal counts force the present-power multiplier in each room.  Consequently the lower and
upper value ratios are positive roots of powered room equations with policy-independent
coefficients.  Uniqueness of those roots gives uniqueness from the edge upwards.
-/

namespace SafeAgents.OpenHier.PoweredChain

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- A steady policy is lawful; the powered chain has an action at every move situation. -/
theorem steady_laws {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : (poweredData m d v).Steady places p V W) :
    (poweredData m d v).LawsIn places p :=
  h.laws (fun _ hs hm => menu hs hm)

/-- The upstream value recursion, with the power factor forced by the goal count. -/
theorem steady_upper {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (h : (poweredData m d v).Steady places p V W) :
    W upHome = p upHome true *
        (upperFactor m * stayExp m.ωr (d Place.upper true) +
          expFactor m.ωr (d Place.upper true) * W upHome) +
      p upHome false *
        (upperFactor m * stayExp m.ωr (d Place.upper false) +
          expFactor m.ωr (d Place.upper false) * W downHome) := by
  have hp : (poweredData m d v).LawsIn places p := steady_laws h
  have e := h.lows.move (⟨(), Place.upper⟩ : Σ i, Room i) [] up_mem moves_up
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_upper_of_counts hx hp₀ hp h.counts W true,
    lowAfter_upper_of_counts hx hp₀ hp h.counts W false]
  rfl

/-- The downstream value recursion, with the power factor forced by the goal count. -/
theorem steady_lower {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (h : (poweredData m d v).Steady places p V W) :
    W downHome = p downHome true *
        (lowerFactor m * stayExp m.ωr (d Place.lower true) +
          expFactor m.ωr (d Place.lower true) * W downHome) +
      p downHome false *
        (lowerFactor m * stayExp m.ωr (d Place.lower false) +
          expFactor m.ωr (d Place.lower false) * W away) := by
  have hp : (poweredData m d v).LawsIn places p := steady_laws h
  have e := h.lows.move (⟨(), Place.lower⟩ : Σ i, Room i) [] down_mem moves_down
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_lower_of_counts hx hp₀ hp h.counts W true,
    lowAfter_lower_of_counts hx hp₀ hp h.counts W false]
  rfl

/-- The value at the edge of a steady policy. -/
theorem powered_edge_value {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : (poweredData m d v).Steady places p V W) : W away = v :=
  h.lows.edge away away_mem (no_hand away_mem) edge_away

/-- The downstream ratio `W downHome / v` is a root of the powered room equation whose
coefficients use the fixed downstream power factor. -/
theorem steady_lower_root {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (h : (poweredData m d v).Steady places p V W) :
    roomEquation (m.β / m.η) (roomA m (d Place.lower))
      (poweredC m (d Place.lower) v (lowerFactor m))
      (poweredD m (d Place.lower) v (lowerFactor m)) (W downHome / v) = 0 := by
  have h1 : 0 < W downHome := h.lows.pos downHome down_mem
  have h2 : 0 < W away := h.lows.pos away away_mem
  have hrule := rule_lower_ratio (m := m) (d := d) (v := v) h1 h2
  have hpt := (h.rule downHome down_mem moves_down true).trans hrule.1
  have hpf := (h.rule downHome down_mem moves_down false).trans hrule.2
  have hroot : roomEquation (m.β / m.η) (roomA m (d Place.lower))
      (poweredC m (d Place.lower) (W away) (lowerFactor m))
      (poweredD m (d Place.lower) (W away) (lowerFactor m)) (W downHome / W away) = 0 := by
    apply roomEquation_of_powered_step (m := m) (d := d Place.lower)
      (k := lowerFactor m) (div_pos h1 h2) h2 hpt hpf
    rw [div_mul_cancel₀ _ h2.ne']
    exact steady_lower hx hp₀ h
  rwa [powered_edge_value h] at hroot

/-- The upstream ratio `W upHome / W downHome` is a root of the powered room equation whose
coefficients use the fixed upstream power factor and the downstream value as outside value. -/
theorem steady_upper_root {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (h : (poweredData m d v).Steady places p V W) :
    roomEquation (m.β / m.η) (roomA m (d Place.upper))
      (poweredC m (d Place.upper) (W downHome) (upperFactor m))
      (poweredD m (d Place.upper) (W downHome) (upperFactor m))
      (W upHome / W downHome) = 0 := by
  have h1 : 0 < W upHome := h.lows.pos upHome up_mem
  have h2 : 0 < W downHome := h.lows.pos downHome down_mem
  have hrule := rule_upper_ratio (m := m) (d := d) (v := v) h1 h2
  have hpt := (h.rule upHome up_mem moves_up true).trans hrule.1
  have hpf := (h.rule upHome up_mem moves_up false).trans hrule.2
  apply roomEquation_of_powered_step (m := m) (d := d Place.upper)
    (k := upperFactor m) (div_pos h1 h2) h2 hpt hpf
  rw [div_mul_cancel₀ _ h2.ne']
  exact steady_upper hx hp₀ h

/-- Two steady policies have the same downstream value. -/
theorem steady_lower_value_unique {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {W W' : Sit Unit Room → ℝ}
    (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η)
    (hη : 0 < m.η) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hv : 0 < v)
    (h : (poweredData m d v).Steady places p V W)
    (h' : (poweredData m d v).Steady places p' V' W') :
    W downHome = W' downHome := by
  have h1 : 0 < W downHome := h.lows.pos downHome down_mem
  have h1' : 0 < W' downHome := h'.lows.pos downHome down_mem
  have hroot := steady_lower_root hx hp₀ h
  have hroot' := steady_lower_root hx hp₀ h'
  have hratio : W downHome / v = W' downHome / v :=
    poweredRoom_ratio_unique (m := m) (d := d Place.lower)
      (u := W downHome / v) (u' := W' downHome / v) (v := v) (k := lowerFactor m)
      hβ0 hβ1 hη hr (fun a => hd Place.lower a) (lowerFactor_pos m)
      (div_pos h1 hv) (div_pos h1' hv) hv hroot hroot'
  calc
    W downHome = (W downHome / v) * v := (div_mul_cancel₀ _ hv.ne').symm
    _ = (W' downHome / v) * v := congrArg (fun x : ℝ => x * v) hratio
    _ = W' downHome := div_mul_cancel₀ _ hv.ne'

/-- Once downstream values agree, two steady policies have the same upstream value. -/
theorem steady_upper_value_unique {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {W W' : Sit Unit Room → ℝ}
    (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η)
    (hη : 0 < m.η) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (h : (poweredData m d v).Steady places p V W)
    (h' : (poweredData m d v).Steady places p' V' W')
    (hdown : W downHome = W' downHome) :
    W upHome = W' upHome := by
  have h1 : 0 < W upHome := h.lows.pos upHome up_mem
  have h1' : 0 < W' upHome := h'.lows.pos upHome up_mem
  have h2 : 0 < W downHome := h.lows.pos downHome down_mem
  have hroot := steady_upper_root hx hp₀ h
  have hroot' := steady_upper_root hx hp₀ h'
  rw [← hdown] at hroot'
  have hratio : W upHome / W downHome = W' upHome / W downHome :=
    poweredRoom_ratio_unique (m := m) (d := d Place.upper)
      (u := W upHome / W downHome) (u' := W' upHome / W downHome)
      (v := W downHome) (k := upperFactor m) hβ0 hβ1 hη hr
      (fun a => hd Place.upper a) (upperFactor_pos m)
      (div_pos h1 h2) (div_pos h1' h2) h2 hroot hroot'
  calc
    W upHome = (W upHome / W downHome) * W downHome := (div_mul_cancel₀ _ h2.ne').symm
    _ = (W' upHome / W downHome) * W downHome :=
      congrArg (fun x : ℝ => x * W downHome) hratio
    _ = W' upHome := div_mul_cancel₀ _ h2.ne'

/-- Goal counts and long-term values of two steady policies agree on all three situations. -/
theorem steady_values_unique {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {W W' : Sit Unit Room → ℝ}
    (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η)
    (hη : 0 < m.η) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hv : 0 < v)
    (h : (poweredData m d v).Steady places p V W)
    (h' : (poweredData m d v).Steady places p' V' W') :
    (∀ s ∈ places, V () s = V' () s) ∧ (∀ s ∈ places, W s = W' s) := by
  have hdown := steady_lower_value_unique hx hp₀ hβ0 hβ1 hη hr hd hv h h'
  have hup := steady_upper_value_unique hx hp₀ hβ0 hβ1 hη hr hd h h' hdown
  have he : W away = W' away := (powered_edge_value h).trans (powered_edge_value h').symm
  constructor
  · intro s hs
    rw [counts_eq_goalCount hp₀ (steady_laws h) h.counts hs,
      counts_eq_goalCount hp₀ (steady_laws h') h'.counts hs]
  · intro s hs
    rcases eq_or hs with rfl | rfl | rfl
    · exact hup
    · exact hdown
    · exact he

/-- Two steady policies give the same robot law wherever the robot chooses. -/
theorem steady_policy_unique {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {W W' : Sit Unit Room → ℝ}
    (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η)
    (hη : 0 < m.η) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hv : 0 < v)
    (h : (poweredData m d v).Steady places p V W)
    (h' : (poweredData m d v).Steady places p' V' W') :
    ∀ s ∈ places, (poweredData m d v).Moves s → ∀ a, p s a = p' s a := by
  have hW := (steady_values_unique hx hp₀ hβ0 hβ1 hη hr hd hv h h').2
  intro s hs hm a
  rw [h.rule s hs hm a, h'.rule s hs hm a]
  exact ruleOf_congr staysIn hW hs hm a

/-- **Exactly one consistent policy in the powered one-way chain.** Positive durations give
`TimeRuns`; no `SameTime` assumption is needed. Existence uses the general `steady_exists`
theorem and the explicit goal-count solution, and uniqueness is the edge-upwards induction above. -/
theorem steady_exactly_one_of_positiveDurations (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η)
    (hd : ∀ x a, 0 < d x a) (hv : 0 < v) :
    ∃ p V W, (poweredData m d v).LawsIn places p ∧
      (poweredData m d v).Steady places p V W ∧
      ∀ p' V' W', (poweredData m d v).Steady places p' V' W' →
        ∀ s ∈ places, (poweredData m d v).Moves s → ∀ a, p' s a = p s a := by
  have hS : (poweredData m d v).Sound := sound hp₀ hζ hr (fun x a => (hd x a).le) hv
  have hF : (poweredData m d v).StaysIn places := staysIn
  have hT : (poweredData m d v).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (poweredData m d v).Moves s →
      ((poweredData m d v).base.menuAt s).Nonempty :=
    fun _ hs hs' => menu hs hs'
  have hV : ∀ q, (poweredData m d v).LawsIn places q →
      ∃ U, (poweredData m d v).CountsOn places q U :=
    fun q hq => countsOn_exists hp₀ q hq
  obtain ⟨q, U, Z, hq, h⟩ := steady_exists handLaw hS hF hT hm hV
  refine ⟨q, U, Z, hq, h, fun p' V' W' h' => ?_⟩
  exact steady_policy_unique hx hp₀ hβ0 hβη hη hr hd hv h' h

end SafeAgents.OpenHier.PoweredChain
