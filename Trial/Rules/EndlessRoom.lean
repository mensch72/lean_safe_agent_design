import Trial.Rules.EndlessRuleCut

/-!
# A room that the robot may leave: the smallest play in which a situation recurs (trial)

A robot is in a room. It may stay, and then the same situation comes back; or it may leave, and then
the play is at its edge. Each move takes the same time `d > 0`. The human may have waypoints. The
examples on the note's rule where situations recur are of this kind:

* `Trial/Rules/EndlessRuleExample.lean`: an example with exactly three consistent policies;
* `Trial/Rules/EndlessRuleSwing.lean`: plays that are cut off later and later have no limit;
* `Trial/Rules/EndlessRuleThree.lean`: for every `β > η`, data with three consistent policies;
* `Trial/Rules/EndlessRuleHelp.lean`: the same for `β = η`, if the human needs the robot's help.

This file proves the laws of the data for all of them (`EndlessRoom.sound`, `.staysIn`, `.timeRuns`)
and computes the rule and the recursions in the room (`.rule_home`, `.goalsAdd`, `.lowStepRoom`,
`.steady_home`, `.cut_home`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier.EndlessRoom

open Hierarchy Constrained

/-- The states of the only model: `true` is the room, `false` the place outside.

* the argument: the name of the model; there is only one -/
abbrev Room (_ : Unit) : Type := Bool

/-- **The room.** The robot may stay (`true`) or leave (`false`). The laws under a policy are not
read; they are 0.

* `d`: the time that each move takes
* `y`: the waypoints of the human in the room -/
noncomputable def room (d : ℝ) (y : Finset (Option Unit × Bool)) :
    WayModel ℝ ℝ Unit Unit Bool Bool where
  terminal x := !x
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := y
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf _ a := Meas.pure (d, a)
  rank x := if x then 1 else 0

/-- **The hierarchy with this one model.**

* `d`, `y`: as in `room` -/
noncomputable def oneModel (d : ℝ) (y : Finset (Option Unit × Bool)) :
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
noncomputable def roomData (m : MetricPar) (d : ℝ) (y : Finset (Option Unit × Bool))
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

variable {m : MetricPar} {d : ℝ} {y : Finset (Option Unit × Bool)} {aim : Bool → Meas ℝ ℝ} {e v : ℝ}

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
theorem sound (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hr : 0 < m.ωr) (hd : 0 ≤ d)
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
    exact hd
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
theorem timeRuns (hd : 0 < d) : (roomData m d y aim e v).TimeRuns places :=
    fun ix up hs hm a _ => by
  cases eq_home hs hm
  exact Or.inl ⟨(d, a), by simp [roomData, oneModel, room, Meas.pure], hd⟩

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
      (2 : ℝ) ^ (-(m.η * (roomData m d y aim e v).powerOf V home)) * stayExp m.ωr d +
        expFactor m.ωr d * W [⟨(), a⟩] :=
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
noncomputable def goalsAdd (m : MetricPar) (d : ℝ) (y : Finset (Option Unit × Bool))
    (aim : Bool → Meas ℝ ℝ) (e v : ℝ) (p : Sit Unit Room → Bool → ℝ) (V : Sit Unit Room → ℝ) : ℝ :=
  ∑ y' ∈ y, (roomData m d y aim e v).wayTerm p () (⟨(), true⟩ : Σ i, Room i) [] y' * V [⟨(), y'.2⟩]

/-- **What the recursion for `V_L` gives in the room.**

* `m`, `d`, `y`, `aim`, `e`, `v`: the data
* `p`: the policy
* `V`, `w`: the numbers of goals, and the value of `V_L` in the room after the move

The result is a number. -/
noncomputable def lowStepRoom (m : MetricPar) (d : ℝ) (y : Finset (Option Unit × Bool))
    (aim : Bool → Meas ℝ ℝ) (e v : ℝ) (p : Sit Unit Room → Bool → ℝ)
    (V : Unit → Sit Unit Room → ℝ) (w : ℝ) : ℝ :=
  p home true * ((2 : ℝ) ^ (-(m.η * (roomData m d y aim e v).powerOf V home)) * stayExp m.ωr d +
      expFactor m.ωr d * w) +
    p home false * ((2 : ℝ) ^ (-(m.η * (roomData m d y aim e v).powerOf V home)) * stayExp m.ωr d +
      expFactor m.ωr d * v)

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

end SafeAgents.OpenHier.EndlessRoom
