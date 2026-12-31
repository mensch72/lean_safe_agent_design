import Trial.Rules.EndlessRuleCut
import Trial.Rules.EndlessRuleOne

/-!
# A room whose two robot actions may take different times

A robot may stay in a room, returning to the same situation, or leave for the edge. The duration is
a function `d : Bool → ℝ` of the action, so `d true` and `d false` may differ. The human may have
waypoints. This is the action-dependent-duration counterpart of `Trial/Rules/EndlessRoom.lean`.

The file proves `sound`, `staysIn`, `timeRuns`, `menu`, `noHand_empty` and
`noHand_of_aim_invariant`; computes `after_home`, `lowAfter_home`, `rule_home`, `goalsAdd` and
`lowStepRoom`; and provides `countsOn_exists`, `steady_mk`, `steady_home` and their no-waypoint
specialisations. `not_sameTime` shows that `d true ≠ d false` is incompatible with `SameTime`.
-/

namespace SafeAgents.OpenHier.EndlessRoomDifferent

open Hierarchy Constrained

/-- The states of the only model: `true` is the room, `false` the place outside.

* the argument: the name of the model; there is only one -/
abbrev Room (_ : Unit) : Type := Bool

/-- **The room.** The robot may stay (`true`) or leave (`false`). The laws under a policy are not
read; they are 0.

* `d`: the time that each move takes
* `y`: the waypoints of the human in the room -/
noncomputable def room (d : Bool → ℝ) (y : Finset (Option Unit × Bool)) :
    WayModel ℝ ℝ Unit Unit Bool Bool where
  terminal x := !x
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := y
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf _ a := Meas.pure (d a, a)
  rank x := if x then 1 else 0

/-- **The hierarchy with this one model.**

* `d`, `y`: as in `room` -/
noncomputable def oneModel (d : Bool → ℝ) (y : Finset (Option Unit × Bool)) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit Room where
  model _ := room d y
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- **The data of the metric and the rule.**

* `m`: the numbers of the metric
* `d`, `y`: as in `room`
* `aim`: for each action of the robot, the law of the duration towards a waypoint
* `e`: the weighted number of goals outside
* `v`: the value of `V_L` outside -/
noncomputable def roomData (m : MetricPar) (d : Bool → ℝ) (y : Finset (Option Unit × Bool))
    (aim : Bool → Meas ℝ ℝ) (e v : ℝ) : OpenHier Unit Unit Bool Unit Room where
  base := oneModel d y
  aimOf _ _ _ _ := aim
  par := m
  edgeV _ _ := e
  edgeVL _ := v

/-- The situation in the room. -/
def home : Sit Unit Room := [⟨(), true⟩]

/-- The situation outside. -/
def away : Sit Unit Room := [⟨(), false⟩]

/-- The two situations of a play. -/
def places : Finset (Sit Unit Room) := {home, away}

/-- the room is one of the two situations. -/
theorem home_mem : home ∈ places := Finset.mem_insert_self _ _

/-- the place outside is one of the two situations. -/
theorem away_mem : away ∈ places := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

variable {m : MetricPar} {d : Bool → ℝ} {y : Finset (Option Unit × Bool)} {aim : Bool → Meas ℝ ℝ} {e v : ℝ}

/-! ### The laws of the data -/

/-- No hand-over is due in the two situations.

* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `x`: the state

The result is an equation. -/
theorem hand_none (x : Bool) : (oneModel d y).hand [(⟨(), x⟩ : Σ i, Room i)] = none := by
  cases x <;> simp [hand, enterStep, exitStep, oneModel, room]

/-- In a longer chain the place outside is handed over to the model above.

* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `j`, `up`: the chain above

The result is an equation. -/
theorem hand_end (j : Σ i, Room i) (up : Sit Unit Room) :
    (oneModel d y).hand ((⟨(), false⟩ : Σ i, Room i) :: j :: up) =
      some (Meas.pure ((⟨(), false⟩ : Σ i, Room i) :: up)) := by
  simp [hand, exitStep, oneModel, room, Meas.map, Meas.pure]

/-- A hand-over is due only at the place outside, in a longer chain.

* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `s`, `μ`, `h`: a situation where a hand-over is due, and its law

The result is the form of the situation and of the law. -/
theorem of_hand {s : Sit Unit Room} {μ : Meas ℝ (Sit Unit Room)}
    (h : (oneModel d y).hand s = some μ) :
    ∃ j up, s = (⟨(), false⟩ : Σ i, Room i) :: j :: up ∧
      μ = Meas.pure ((⟨(), false⟩ : Σ i, Room i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] => exact absurd ((hand_none x).symm.trans h) (by simp)
  | ⟨_, true⟩ :: j :: up => exact absurd h (by simp [hand, enterStep, oneModel, room])
  | ⟨_, false⟩ :: j :: up =>
    exact ⟨j, up, rfl, (Option.some.inj ((hand_end j up).symm.trans h)).symm⟩

/-- Hand-overs lower the rank: they shorten the chain.

* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit) -/
theorem handLaw : (oneModel d y).HandLaw := by
  intro s μ hμ s' hs'
  obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
  exact Nat.lt_succ_self _

/-- The robot chooses in the room.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit) -/
theorem moves_home : (roomData m d y aim e v).Moves home :=
  ⟨hand_none true, by simp [roomData, home, atEdge, oneModel, room]⟩

/-- Outside is the edge.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit) -/
theorem edge_away : (roomData m d y aim e v).base.atEdge away = true := by
  simp [roomData, away, atEdge, oneModel, room]

/-- A situation of the set is one of the two.

* `s`, `hs`: the situation

The result is an alternative. -/
theorem eq_or {s : Sit Unit Room} (hs : s ∈ places) : s = home ∨ s = away :=
  (Finset.mem_insert.1 hs).imp id Finset.mem_singleton.1

/-- No hand-over is due in the set.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `s`, `hs`: a situation of the set

The result is an equation. -/
theorem no_hand {s : Sit Unit Room} (hs : s ∈ places) :
    (roomData m d y aim e v).base.hand s = none := by
  rcases eq_or hs with rfl | rfl
  · exact hand_none true
  · exact hand_none false

/-- A situation of the set where the robot chooses is the one in the room.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `s`, `hs`, `hm`: the situation

The result is an equation. -/
theorem eq_home {s : Sit Unit Room} (hs : s ∈ places) (hm : (roomData m d y aim e v).Moves s) :
    s = home := by
  rcases eq_or hs with rfl | rfl
  · rfl
  · exact absurd (edge_away.symm.trans hm.2) (by simp)

/-- A situation of the set at the edge is the one outside.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `s`, `hs`, `he`: the situation

The result is an equation. -/
theorem eq_away {s : Sit Unit Room} (hs : s ∈ places)
    (he : (roomData m d y aim e v).base.atEdge s = true) : s = away := by
  rcases eq_or hs with rfl | rfl
  · exact absurd (moves_home.2.symm.trans he) (by simp)
  · rfl

/-- **The signs of the data**, if the numbers are in their ranges.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `hp`, `hz`, `hr`: the unit is not negative; the exponent `ζ` and the robot's rate are positive
* `hd`: the time of a move is not negative
* `ha`: the laws of the durations are not negative
* `he`, `hv`: the values outside are in their ranges

The result is a proposition. -/
theorem sound (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hr : 0 < m.ωr) (hd : ∀ a, 0 ≤ d a)
    (ha : ∀ a, Meas.NonNeg (aim a)) (he : 1 ≤ e) (hv : 0 < v) : (roomData m d y aim e v).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp
  zeta := hz
  humans _ := zero_lt_one
  aim _ _ _ _ := ha
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ a _ m' hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact hd a
  handed s μ hμ := by
    obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
    exact Meas.isProb_pure _
  rate := hr
  one_le_edge _ _ := he
  edge_pos _ := hv

/-- The play does not leave the two situations.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit) -/
theorem staysIn : (roomData m d y aim e v).StaysIn places where
  hand s hs μ hμ := absurd ((no_hand hs).symm.trans hμ) (by simp)
  move ix up hs hm a _ m' hm' := by
    cases eq_home hs hm
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
    cases a
    · exact away_mem
    · exact home_mem
  way ix up hs hm _ y' _ := by
    cases eq_home hs hm
    rcases y' with ⟨_, x⟩
    cases x
    · exact away_mem
    · exact home_mem

/-- Every move takes time.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `hd`: the time of a move is positive

The result is a proposition. -/
theorem timeRuns (hd : ∀ a, 0 < d a) : (roomData m d y aim e v).TimeRuns places :=
    fun ix up hs hm a _ => by
  cases eq_home hs hm
  exact Or.inl ⟨(d a, a), by simp [roomData, oneModel, room, Meas.pure], hd a⟩

/-- The robot has some action wherever it chooses.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `s`, `hs`, `hm`: a situation of the set where the robot chooses

The result is that the menu is not empty. -/
theorem menu {s : Sit Unit Room} (hs : s ∈ places) (hm : (roomData m d y aim e v).Moves s) :
    ((roomData m d y aim e v).base.menuAt s).Nonempty := by
  cases eq_home hs hm
  exact Finset.univ_nonempty

/-! ### The equations in the room -/

/-- After a move the value is that of the landing.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `W`: the values of `V_L`
* `a`: the action

The result is an equation. -/
theorem after_home (W : Sit Unit Room → ℝ) (a : Bool) :
    (roomData m d y aim e v).after W home a = W [⟨(), a⟩] :=
  Meas.expect_pure _ _

/-- What a move adds in the room, with the discounted value of the landing.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `V`: the weighted numbers of goals
* `W`: the values of `V_L`
* `a`: the action

The result is an equation. -/
theorem lowAfter_home (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (a : Bool) :
    (roomData m d y aim e v).lowAfter V W (⟨(), true⟩ : Σ i, Room i) [] a =
      (2 : ℝ) ^ (-(m.η * (roomData m d y aim e v).powerOf V home)) * stayExp m.ωr (d a) +
        expFactor m.ωr (d a) * W [⟨(), a⟩] :=
  Meas.expect_pure _ _

/-- **The power of the one human** is the level of the weighted number of goals.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `V`: the weighted numbers of goals
* `s`: the situation
* `hx`: the exponent `ξ` is not 0

The result is an equation. -/
theorem powerOf_eq (hx : m.ξ ≠ 0) (V : Unit → Sit Unit Room → ℝ) (s : Sit Unit Room) :
    (roomData m d y aim e v).powerOf V s = 1 / m.ζ * Real.logb 2 (V () s) := by
  show -(1 / m.ξ) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (V h s)))) = _
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  show -(1 / m.ξ) * -(m.ξ * (1 / m.ζ * Real.logb 2 (V () s))) = _
  field_simp

/-- **The rule in the room**: the chances of staying and leaving are in proportion to the powers of
the values of `V_L` with exponent `−β/η`.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `W`, `h1`, `h2`: values of `V_L` that are positive in the room and outside
* `a`: the action

The result is an equation. -/
theorem rule_home {W : Sit Unit Room → ℝ} (h1 : 0 < W home) (h2 : 0 < W away) (a : Bool) :
    (roomData m d y aim e v).ruleOf W home a = W [⟨(), a⟩] ^ (-(m.β / m.η)) /
      (W home ^ (-(m.β / m.η)) + W away ^ (-(m.β / m.η))) := by
  have hpos : ∀ a ∈ (Finset.univ : Finset Bool), 0 < (roomData m d y aim e v).after W home a :=
    fun a _ => by
      rw [after_home]
      cases a
      · exact h2
      · exact h1
  refine (softRule_levelL m.β m.η hpos (Finset.mem_univ a)).trans ?_
  rw [Fintype.sum_bool, after_home, after_home, after_home]
  rfl

/-! ### Numbers for the two situations -/

/-- A function with a given value in the room, and another one elsewhere.

* `o`: the value elsewhere
* `w`: the value in the room
* the last argument: the situation -/
def vals (o w : ℝ) : Sit Unit Room → ℝ
  | [⟨_, true⟩] => w
  | _ => o

/-- it is at least a bound if both values are.

* `o`, `w`, `b`, `h1`, `h2`: the values and the bound
* `s`: the situation

The result is an inequality. -/
theorem le_vals {o w b : ℝ} (h1 : b ≤ o) (h2 : b ≤ w) (s : Sit Unit Room) : b ≤ vals o w s := by
  unfold vals
  split
  · exact h2
  · exact h1

/-- it is positive if both values are.

* `o`, `w`, `h1`, `h2`: the values
* `s`: the situation

The result is an inequality. -/
theorem vals_pos {o w : ℝ} (h1 : 0 < o) (h2 : 0 < w) (s : Sit Unit Room) : 0 < vals o w s := by
  unfold vals
  split
  · exact h2
  · exact h1

/-- **What the recursion for the number of goals adds in the room.**

* `m`, `d`, `y`, `aim`, `e`, `v`: the data
* `p`: the policy
* `V`: the numbers of goals

The result is the sum over the waypoints. -/
noncomputable def goalsAdd (m : MetricPar) (d : Bool → ℝ) (y : Finset (Option Unit × Bool))
    (aim : Bool → Meas ℝ ℝ) (e v : ℝ) (p : Sit Unit Room → Bool → ℝ) (V : Sit Unit Room → ℝ) : ℝ :=
  ∑ y' ∈ y, (roomData m d y aim e v).wayTerm p () (⟨(), true⟩ : Σ i, Room i) [] y' * V [⟨(), y'.2⟩]

/-- **What the recursion for `V_L` gives in the room.**

* `m`, `d`, `y`, `aim`, `e`, `v`: the data
* `p`: the policy
* `V`, `w`: the numbers of goals, and the value of `V_L` in the room after the move

The result is a number. -/
noncomputable def lowStepRoom (m : MetricPar) (d : Bool → ℝ) (y : Finset (Option Unit × Bool))
    (aim : Bool → Meas ℝ ℝ) (e v : ℝ) (p : Sit Unit Room → Bool → ℝ)
    (V : Unit → Sit Unit Room → ℝ) (w : ℝ) : ℝ :=
  p home true * ((2 : ℝ) ^ (-(m.η * (roomData m d y aim e v).powerOf V home)) * stayExp m.ωr (d true) +
      expFactor m.ωr (d true) * w) +
    p home false * ((2 : ℝ) ^ (-(m.η * (roomData m d y aim e v).powerOf V home)) * stayExp m.ωr (d false) +
      expFactor m.ωr (d false) * v)

/-- **A family of numbers for plays that are cut off**, from two sequences of values in the room.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `he`, `hv`: the values outside are in their ranges
* `c`, `w`, `hc`, `hw`: the numbers of goals and the values of `V_L` in the room, for each number of
  moves
* `e1`, `e2`: they follow the recursion

The result is that they are the numbers of plays that are cut off. -/
theorem cutRun_mk (he : 1 ≤ e) (hv : 0 < v) {c w : ℕ → ℝ} (hc : ∀ n, 1 ≤ c n) (hw : ∀ n, 0 < w n)
    (e1 : ∀ n, c (n + 1) = 1 + goalsAdd m d y aim e v
      ((roomData m d y aim e v).ruleOf (vals v (w n))) (vals e (c n)))
    (e2 : ∀ n, w (n + 1) = lowStepRoom m d y aim e v
      ((roomData m d y aim e v).ruleOf (vals v (w n)))
      (fun _ => vals e (c (n + 1))) (w n)) :
    (roomData m d y aim e v).CutRun places (fun n _ => vals e (c n)) fun n => vals v (w n) where
  one_le n _ s _ := le_vals he (hc n) s
  pos n s _ := vals_pos hv (hw n) s
  hand _ s hs μ hμ := absurd ((no_hand hs).symm.trans hμ) (by simp)
  edge _ s hs _ he' := by
    obtain rfl := eq_away hs he'
    exact ⟨fun _ => rfl, rfl⟩
  move n ix up hs hm := by
    cases eq_home hs hm
    refine ⟨fun _ => e1 n, (e2 n).trans ?_⟩
    refine Eq.trans ?_ (Fintype.sum_bool _).symm
    rw [lowAfter_home, lowAfter_home]
    rfl

/-- **Conversely the values in the room follow the recursion.**

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `V`, `W`, `h`: the numbers of plays that are cut off
* `n`: the number of moves

The result is the two equations. -/
theorem cut_home {V : ℕ → Unit → Sit Unit Room → ℝ} {W : ℕ → Sit Unit Room → ℝ}
    (h : (roomData m d y aim e v).CutRun places V W) (n : ℕ) :
    V (n + 1) () home =
        1 + goalsAdd m d y aim e v ((roomData m d y aim e v).ruleOf (W n)) (V n ()) ∧
      W (n + 1) home = lowStepRoom m d y aim e v ((roomData m d y aim e v).ruleOf (W n)) (V (n + 1))
        (W n home) := by
  obtain ⟨e1, e2⟩ := h.move n (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home
  have h2 : W n away = v := (h.edge n away away_mem (no_hand away_mem) edge_away).2
  refine ⟨e1 (), e2.trans ((Fintype.sum_bool _).trans ?_)⟩
  rw [lowAfter_home, lowAfter_home]
  unfold lowStepRoom
  rw [← h2]
  rfl

/-- The long-term recursion with no waypoints and unit goal counts. -/
theorem lowStepRoom_noWays (hx : m.ξ ≠ 0) (p : Sit Unit Room → Bool → ℝ) (w : ℝ) :
    lowStepRoom m d ∅ aim 1 v p (fun _ => vals 1 1) w =
      p home true * (stayExp m.ωr (d true) + expFactor m.ωr (d true) * w) +
        p home false * (stayExp m.ωr (d false) + expFactor m.ωr (d false) * v) := by
  unfold lowStepRoom
  rw [powerOf_eq hx]
  simp [home, vals]

/-- **A consistent policy from its numbers in the room.**

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `he`, `hv`: the values outside are in their ranges
* `p`: the policy
* `c`, `w`, `hc`, `hw`: the number of goals and the value of `V_L` in the room
* `e1`, `e2`: they solve the recursion
* `e3`: the rule computed from them is the policy

The result is that the policy is consistent, with these numbers. -/
theorem steady_mk (he : 1 ≤ e) (hv : 0 < v) {p : Sit Unit Room → Bool → ℝ} {c w : ℝ} (hc : 1 ≤ c)
    (hw : 0 < w) (e1 : c = 1 + goalsAdd m d y aim e v p (vals e c))
    (e2 : w = lowStepRoom m d y aim e v p (fun _ => vals e c) w)
    (e3 : ∀ a, p home a = (roomData m d y aim e v).ruleOf (vals v w) home a) :
    (roomData m d y aim e v).Steady places p (fun _ => vals e c) (vals v w) where
  counts := ⟨fun _ s _ => le_vals he hc s,
    fun _ s hs μ hμ => absurd ((no_hand hs).symm.trans hμ) (by simp), fun _ s hs _ he' => by
      obtain rfl := eq_away hs he'
      rfl, fun _ ix up hs hm => by
      cases eq_home hs hm
      exact e1⟩
  lows := ⟨fun s _ => vals_pos hv hw s,
    fun s hs μ hμ => absurd ((no_hand hs).symm.trans hμ) (by simp), fun s hs _ he' => by
      obtain rfl := eq_away hs he'
      rfl, fun ix up hs hm => by
      cases eq_home hs hm
      refine Eq.trans ?_ (Fintype.sum_bool _).symm
      rw [lowAfter_home, lowAfter_home]
      exact e2⟩
  rule s hs hm a := by
    cases eq_home hs hm
    exact e3 a

/-- A steady policy in the no-waypoint room follows from its long-term recursion and rule equation. -/
theorem steady_mk_noWays (hv : 0 < v) {p : Sit Unit Room → Bool → ℝ} {w : ℝ} (hw : 0 < w)
    (e2 : w = lowStepRoom m d ∅ aim 1 v p (fun _ => vals 1 1) w)
    (e3 : ∀ a, p home a = (roomData m d ∅ aim 1 v).ruleOf (vals v w) home a) :
    (roomData m d ∅ aim 1 v).Steady places p (fun _ => vals 1 1) (vals v w) := by
  refine steady_mk (m := m) (d := d) (y := ∅) (aim := aim) (e := 1) (v := v)
    le_rfl hv le_rfl hw ?_ e2 e3
  simp [goalsAdd]

/-- **The number of goals is finite whatever the robot does**, if no waypoint is in the room.

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `hS`: the signs of the data
* `he`: the number outside is at least 1
* `hy`: the waypoints are outside
* `p`, `h`: a policy that gives laws on the menus

The result is that the recursion has a solution. -/
theorem countsOn_exists (hS : (roomData m d y aim e v).Sound) (he : 1 ≤ e)
    (hy : ∀ y' ∈ y, y'.2 = false)
    (p : Sit Unit Room → Bool → ℝ) (h : (roomData m d y aim e v).LawsIn places p) :
    ∃ V, (roomData m d y aim e v).CountsOn places p V := by
  have h0 : 0 ≤ goalsAdd m d y aim e v p (vals e e) := Finset.sum_nonneg fun y' _ => mul_nonneg
    (wayTerm_nonneg hS () y' fun a _ => (h home home_mem moves_home).1 a)
    (zero_le_one.trans (le_vals he he _))
  refine ⟨fun _ => vals e (1 + goalsAdd m d y aim e v p (vals e e)),
    fun _ s _ => le_vals he (le_add_of_nonneg_right h0) s,
    fun _ s hs μ hμ => absurd ((no_hand hs).symm.trans hμ) (by simp), fun _ s hs _ he' => ?_,
    fun _ ix up hs hm => ?_⟩
  · obtain rfl := eq_away hs he'
    rfl
  · cases eq_home hs hm
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y' hy' => congrArg _ ?_)
    rw [hy y' hy']
    rfl

/-- Goal counts exist for every law when there are no waypoints and the edge count is one. -/
theorem countsOn_exists_noWays (hS : (roomData m d ∅ aim 1 v).Sound)
    (p : Sit Unit Room → Bool → ℝ) (hp : (roomData m d ∅ aim 1 v).LawsIn places p) :
    ∃ V, (roomData m d ∅ aim 1 v).CountsOn places p V :=
  countsOn_exists hS le_rfl (by simp) p hp

/-- **The numbers of goals and the values of `V_L` of a consistent policy follow the recursion in
the room.**

* `m`: the numbers of the metric (implicit)
* `d`: the time that each move takes (implicit)
* `y`: the waypoints of the human in the room (implicit)
* `aim`: for each action of the robot, the law of the duration towards a waypoint (implicit)
* `e`: the weighted number of goals outside (implicit)
* `v`: a number (implicit)
* `p`, `V`, `W`, `h`: a policy with its numbers

The result is the two equations. -/
theorem steady_home {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : (roomData m d y aim e v).Steady places p V W) :
    V () home = 1 + goalsAdd m d y aim e v p (V ()) ∧
      W home = lowStepRoom m d y aim e v p V (W home) := by
  have h2 : W away = v := h.lows.edge away away_mem (no_hand away_mem) edge_away
  refine ⟨h.counts.move () (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home,
    (h.lows.move (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home).trans
    ((Fintype.sum_bool _).trans ?_)⟩
  rw [lowAfter_home, lowAfter_home]
  unfold lowStepRoom
  rw [← h2]
  rfl

/-- The one-room fixed-point equation after division by `u ^ b`. -/
noncomputable def normalizedRoomEquation (b A C D u : ℝ) : ℝ :=
  u + A * u ^ (1 - b) - D - C * u ^ (-b)

/-- The one-room fixed-point polynomial before normalization. -/
noncomputable def roomEquation (b A C D u : ℝ) : ℝ :=
  u ^ (b + 1) + A * u - D * u ^ b - C

/-- Division by the positive factor `u ^ b` gives the normalized one-room equation. -/
theorem roomEquation_eq_mul_normalized {b A C D u : ℝ} (hu : 0 < u) :
    roomEquation b A C D u = u ^ b * normalizedRoomEquation b A C D u := by
  have e1 : u ^ (b + 1) = u ^ b * u := by
    rw [Real.rpow_add hu, Real.rpow_one]
  have e2 : u = u ^ b * u ^ (1 - b) := by
    calc
      u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ = u ^ (b + (1 - b)) := by congr 1 <;> ring
      _ = u ^ b * u ^ (1 - b) := Real.rpow_add hu _ _
  have e3 : (1 : ℝ) = u ^ b * u ^ (-b) := by
    rw [← Real.rpow_add hu]
    simp
  unfold roomEquation normalizedRoomEquation
  rw [e1]
  linear_combination A * e2 - C * e3

/-- The normalized one-room equation is strictly increasing for `0 ≤ b ≤ 1`. -/
theorem normalizedRoomEquation_strictMonoOn {b A C D : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA : 0 ≤ A) (hC : 0 < C) :
    StrictMonoOn (normalizedRoomEquation b A C D) (Set.Ioi 0) := by
  intro u hu v hv huv
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have h1 : u ^ (1 - b) ≤ v ^ (1 - b) :=
    Real.rpow_le_rpow hu0.le huv.le (sub_nonneg.2 hb1)
  have h2 : v ^ (-b) ≤ u ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hu0 huv.le (neg_nonpos.2 hb0)
  have h1' := mul_le_mul_of_nonneg_left h1 hA
  have h2' := mul_le_mul_of_nonneg_left h2 hC.le
  simp only [normalizedRoomEquation]
  linarith

/-- Two positive roots of the normalized one-room equation coincide. -/
theorem normalizedRoomEquation_root_unique {b A C D u v : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA : 0 ≤ A) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v)
    (hu0 : normalizedRoomEquation b A C D u = 0)
    (hv0 : normalizedRoomEquation b A C D v = 0) : u = v := by
  have hm := normalizedRoomEquation_strictMonoOn (D := D) hb0 hb1 hA hC
  rcases lt_trichotomy u v with h | h | h
  · have hlt := hm hu hv h
    linarith
  · exact h
  · have hlt := hm hv hu h
    linarith

/-- With no waypoints, the robot has no hand in what a human can reach. -/
theorem noHand_empty : (roomData m d ∅ aim e v).NoHand places := by
  intro ix up hs hm g z hz
  exact absurd hz (Finset.notMem_empty _)

/-- If the discounted aim laws do not depend on the robot's action, `NoHand` holds. -/
theorem noHand_of_aim_invariant
    (h : ∀ a a', Meas.expect (aim a) (expFactor m.ωH) =
      Meas.expect (aim a') (expFactor m.ωH)) :
    (roomData m d y aim e v).NoHand places := by
  intro ix up hs hm g z hz a ha a' ha'
  cases eq_home hs hm
  exact h a a'

/-- Two actions with different durations witness that `SameTime` fails. -/
theorem not_sameTime (hne : d true ≠ d false) :
    ¬ (roomData m d y aim e v).SameTime places := by
  intro hT
  obtain ⟨t, ht, h⟩ := hT (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home
  have e1 := h true (by simp [roomData, oneModel, room]) (d true, true)
    (by simp [roomData, oneModel, room, Meas.pure])
  have e2 := h false (by simp [roomData, oneModel, room]) (d false, false)
    (by simp [roomData, oneModel, room, Meas.pure])
  exact hne (e1.trans e2.symm)

end SafeAgents.OpenHier.EndlessRoomDifferent
