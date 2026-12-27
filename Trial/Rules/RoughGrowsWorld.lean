import Trial.Rules.RoughGrows
import Trial.Rules.RoughRule

/-!
# An example: a robot that can help or turn away

The world of `RoughGrowsFactor.lean`. There is one person and one model. In each place the robot has
two actions, and both take the time 1.

* `true`, help: the person gets to the next place on the same side. This is the only waypoint that
  the person counts on.
* `false`, turn away: the play goes on at the next place on the other side. The person has no chance
  to get to the waypoint.

After a given number of moves the play is at the edge of the model. There the powers have the given
values `e`, in bits.

`branching m e` is this world as a hierarchy with the numbers `m` of the metric. `branching_ok` and
`branching_sound` show that it meets the conditions of the theorems on hierarchies.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained OpenHier

/-- **a place of the example.**

The result is a type. -/
structure Place where
  /-- the number of moves left -/
  left : ℕ
  /-- on which of the two sides the place is -/
  side : Bool
  /-- how often the robot has turned away so far -/
  away : ℕ

namespace Place

/-- the place after a move. The first argument is the place, the second one the action of the robot:
`true` helps, `false` turns away.

The result is the next place. -/
def next : Place → Bool → Place
  | ⟨k, σ, T⟩, true => ⟨k - 1, σ, T⟩
  | ⟨k, σ, T⟩, false => ⟨k - 1, !σ, T + 1⟩

/-- each move uses up one of the moves.

* `x`: the place
* `a`: the action of the robot: `true` helps, `false` turns away

The result is the equation. -/
theorem next_left (x : Place) (a : Bool) : (x.next a).left = x.left - 1 := by
  cases a <;> rfl

end Place

/-- the states of the only model are the places.

The result is a type. -/
abbrev PlaceSt (_ : Unit) : Type := Place

/-- **the example as a hierarchy with the numbers of the metric.** It has one model, one person of
weight 1, and all volumes are 1.

* `m`: the numbers of the metric
* `e`: the values at the end, in bits, for each place

The result is the hierarchy with the values at its edge. -/
noncomputable def branching (m : MetricPar) (e : Place → ℝ) :
    OpenHier Unit Unit Bool Unit PlaceSt where
  base :=
    { model := fun _ =>
        { terminal := fun x => decide (x.left = 0)
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ x => {(none, x.next true)}
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := fun _ => Finset.univ
          moveLawOf := fun x a => Meas.pure (1, x.next a)
          rank := fun x => x.left }
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => match s with
        | [] => 0
        | ix :: up => ix.2.left + (up.map fun ix => ix.2.left + 1).sum }
  aimOf _ _ _ _ a := if a then Meas.pure 1 else 0
  par := m
  edgeV _ s := match s with
    | [] => 1
    | ix :: _ => (2 : ℝ) ^ (m.ζ * e ix.2)
  edgeVL s := match s with
    | [] => 1
    | ix :: _ => (2 : ℝ) ^ (-(m.η * e ix.2))

/-- the situation in which the play is at the given place and no other model waits.

* `x`: the place

The result is a situation. -/
def sit (x : Place) : Sit Unit PlaceSt := [⟨(), x⟩]

variable {m : MetricPar} {e e' : Place → ℝ}

/-- the only hand-over: a model that is at its end is left, and the play goes on in the model that
waits.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `s`: the situation (implicit)
* `μ`: the law of the hand-over (implicit)
* `h`: `(branching m e).base.hand s = some μ`

The result describes the situation and the law. -/
theorem branching_hand {s : Sit Unit PlaceSt} {μ : Meas ℝ (Sit Unit PlaceSt)}
    (h : (branching m e).base.hand s = some μ) :
    ∃ (x : Place) (j : Σ i, PlaceSt i) (up : Sit Unit PlaceSt), x.left = 0 ∧
      s = (⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up ∧
        μ = Meas.pure ((⟨(), x⟩ : Σ i, PlaceSt i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] =>
    by_cases hx : x.left = 0 <;>
      exact absurd h (by simp [hand, enterStep, exitStep, branching, hx])
  | ⟨_, x⟩ :: j :: up =>
    by_cases hx : x.left = 0
    · refine ⟨x, j, up, hx, rfl, ?_⟩
      have h1 : (branching m e).base.hand ((⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up) =
          some (Meas.pure ((⟨(), x⟩ : Σ i, PlaceSt i) :: up)) := by
        simp [hand, exitStep, branching, hx, Meas.map, Meas.pure]
      exact (Option.some.inj (h1.symm.trans h)).symm
    · exact absurd h (by simp [hand, enterStep, branching, hx])

/-- the robot moves only if there are moves left.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `s`: the situation (implicit)
* `h`: `(branching m e).Moves s`

The result is the place and the models that wait. -/
theorem branching_moves {s : Sit Unit PlaceSt} (h : (branching m e).Moves s) :
    ∃ (x : Place) (up : Sit Unit PlaceSt), x.left ≠ 0 ∧ s = (⟨(), x⟩ : Σ i, PlaceSt i) :: up := by
  match s with
  | [] => exact absurd h.2 (by simp [atEdge])
  | ⟨_, x⟩ :: up =>
    refine ⟨x, up, fun hx => ?_, rfl⟩
    exact absurd h.2 (by simp [atEdge, branching, hx])

/-- there is no hand-over if no other model waits.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `x`: the place

The result is the equation. -/
theorem sit_hand (x : Place) : (branching m e).base.hand (sit x) = none := by
  by_cases hx : x.left = 0 <;> simp [hand, enterStep, exitStep, branching, sit, hx]

/-- the robot moves if there are moves left.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `x`: the place (implicit)
* `hx`: `x.left ≠ 0`

The result is the statement on the situation. -/
theorem sit_moves {x : Place} (hx : x.left ≠ 0) : (branching m e).Moves (sit x) :=
  ⟨sit_hand x, by simp [atEdge, branching, sit, hx]⟩

/-- the rank of the situation is the number of moves left.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `x`: the place

The result is the equation. -/
theorem sit_rank (x : Place) : (branching m e).base.rank (sit x) = x.left := by
  simp [branching, sit]

/-- every play of the example ends, and the robot always has an action.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)

The result is the condition `Ok`. -/
theorem branching_ok : (branching m e).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := branching_hand hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    simp only [branching, List.map_cons, List.sum_cons]
    omega
  way i x up hh ht _ y hy := by
    obtain rfl := Finset.mem_singleton.1 hy
    have hx : x.left ≠ 0 := by simpa [branching] using ht
    simp only [branching, Place.next_left]
    omega
  act i x up hh ht a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    have hx : x.left ≠ 0 := by simpa [branching] using ht
    simp only [branching, Place.next_left]
    omega
  menu s hs he := by
    obtain ⟨x, up, hx, rfl⟩ := branching_moves ⟨hs, he⟩
    exact ⟨true, Finset.mem_univ _⟩

/-- the chances, durations and values of the example are of the kind that the theorems ask for.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `hζ`: `0 < m.ζ`
* `hp`: `0 < m.p₀`
* `hω`: `0 < m.ωr`
* `he`: `∀ (x : Place), 0 ≤ e x`

The result is the condition `Sound`. -/
theorem branching_sound (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (he : ∀ x, 0 ≤ e x) :
    (branching m e).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp.le
  zeta := hζ
  humans _ := zero_lt_one
  aim i h x y a := by
    cases a with
    | true => exact (Meas.isProb_pure (K := ℝ) (1 : ℝ)).1
    | false => exact le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact zero_le_one
  handed s μ hμ := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := branching_hand hμ
    exact Meas.isProb_pure _
  rate := hω
  one_le_edge _ s := by
    match s with
    | [] => exact le_rfl
    | ix :: _ => exact Real.one_le_rpow one_le_two (mul_nonneg hζ.le (he _))
  edge_pos s := by
    match s with
    | [] => exact zero_lt_one
    | ix :: _ => exact Real.rpow_pos_of_pos two_pos _

end SafeAgents.Rough
