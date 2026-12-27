import Trial.Rules.RoughEven

/-!
# With many equal actions, errors can grow fast although all moves take equally long

`near_even` in `RoughEven.lean` bounds how much power and long-term level change if the values at
the edge of a hierarchy are wrong by at most `ε₀` bits, the robot follows the soft rule, and all
moves of a situation take equally long. The factor per move is `evenPace m = max(1 + 2β, 2β/η − 1)`.
The first number comes from `error_grows`. This file has the example for the second one.

* `copies_grow`: for `η < β` and for each number `n` of moves there are two hierarchies in which
  every move takes the time 1. The long-term level differs by as much as one likes below `g^n ε₀`
  bits and the power by as much as one likes below `(1 + 2β/(g − 1) (g^n − 1)) ε₀` bits, with `g =
  2β/η − 1`.
* `evenBounds_iff`: **so the bounds of `near_even` are the least ones that depend only on the
  numbers of the metric, on `ε₀` and on `n`**, for all positive numbers of the metric.

## The example

One person, one model and the places of `RoughGrowsWorld.lean`: a place is the number of moves left,
one of two sides, and how often the robot has turned away. The robot can turn away (action 0), and
it has `K` further actions, which all do the same: they help.

* If the robot helps, the person can go to the next place on the same side. But what they probably
  do is to go to the other side.
* If the robot turns away, the person cannot go where they want. The side stays the same, and one
  more turning away is counted.

At the end the power is `d σ + (B + r) x` and the long-term level `c σ + r x`. Here `σ` is the side,
`r` says how often the robot has turned away, `B` is a fixed number, and `x = log₂ K / (β − η/2)`
grows with the number `K` of helpful actions (`copyAt`).

## Why the errors grow

The long-term count before a move contains the mean of the counts after the actions, with weights in
proportion to their power `−t`, `t = β/η`. Turning away leads to a small count `u`, help to a larger
one `v`, and `K` lies far above `(v/u)^(t−1)` and far below `(v/u)^t`. So the robot almost surely
turns away, but the mean comes almost only from help:

`(K v^(1−t) + u^(1−t)) / (K v^(−t) + u^(−t)) ≈ K v^(1−t) u^t`.

Let the level after turning away have the error `a` and the level after help, on the other side, the
error `−a`. Then the level before the move has the error `(t + (t − 1)) a = (2t − 1) a`, and the
errors on the two sides are opposite again. The chance of help has the error `−2βa` in bits. This
goes into the power, whose error has the other sign from the start.

These statements hold in the limit of many helpful actions. `copy_tends` has the limits, `mixBits`
and `lotBits` are the limits in bits, `mixBits_sub` and `lotBits_sub` their errors.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained OpenHier Filter Topology

/-- The place after an action: the action 0 turns away, all others help.

* `x`: the place before the move
* `a`: the action

The result is a place. -/
def Place.copied (x : Place) (a : ℕ) : Place := if a = 0 then x.later else x.other

/-- With each move the number of moves left goes down by one.

* `x`: the place before the move
* `a`: the action

The result is the equation. -/
theorem copied_left (x : Place) (a : ℕ) : (x.copied a).left = x.left - 1 := by
  unfold Place.copied
  split <;> rfl

/-- **One person, one model, and a robot that can turn away or help, with `K` equal actions for
help.** The person has one waypoint, the next place on the same side. They can reach it for sure if
the robot helps and not at all if it turns away. What they probably do is to go to the place that
`Place.copied` gives. Every move takes the time 1.

* `m`: the numbers of the metric
* `K`: the number of helpful actions
* `f`, `e`: the power and the long-term level at the end, in bits, for each place

The result is a hierarchy with values at its edge. -/
noncomputable def copying (m : MetricPar) (K : ℕ) (f e : Place → ℝ) :
    OpenHier Unit Unit ℕ Unit PlaceSt where
  base :=
    { model := fun _ =>
        { terminal := fun x => decide (x.left = 0)
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ x => {(none, x.next true)}
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := fun _ => Finset.range (K + 1)
          moveLawOf := fun x a => Meas.pure (1, x.copied a)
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
  aimOf _ _ _ _ a := if a = 0 then 0 else Meas.pure 1
  par := m
  edgeV := (branching m f).edgeV
  edgeVL := (branching m e).edgeVL

variable {m : MetricPar} {K : ℕ} {f f' e e' : Place → ℝ} {p : Sit Unit PlaceSt → ℕ → ℝ} {ε₀ : ℝ}

/-- Where a model hands over, it is a place without moves left, below another situation.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `s`, `μ`, `h`: a situation and the law of its hand-over

The result is the form of the situation and of the law. -/
theorem copying_hand {s : Sit Unit PlaceSt} {μ : Meas ℝ (Sit Unit PlaceSt)}
    (h : (copying m K f e).base.hand s = some μ) :
    ∃ (x : Place) (j : Σ i, PlaceSt i) (up : Sit Unit PlaceSt), x.left = 0 ∧
      s = (⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up ∧
        μ = Meas.pure ((⟨(), x⟩ : Σ i, PlaceSt i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] =>
    by_cases hx : x.left = 0 <;>
      exact absurd h (by simp [hand, enterStep, exitStep, copying, hx])
  | ⟨_, x⟩ :: j :: up =>
    by_cases hx : x.left = 0
    · refine ⟨x, j, up, hx, rfl, ?_⟩
      have h1 : (copying m K f e).base.hand ((⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up) =
          some (Meas.pure ((⟨(), x⟩ : Σ i, PlaceSt i) :: up)) := by
        simp [hand, exitStep, copying, hx, Meas.map, Meas.pure]
      exact (Option.some.inj (h1.symm.trans h)).symm
    · exact absurd h (by simp [hand, enterStep, copying, hx])

/-- In a situation that consists of one place there is no hand-over.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `x`: the place

The result is the equation. -/
theorem copying_sit (x : Place) : (copying m K f e).base.hand (sit x) = none := by
  by_cases hx : x.left = 0 <;> simp [hand, enterStep, exitStep, copying, sit, hx]

/-- The robot moves wherever at least one move is left.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `x`, `hx`: a place with at least one move left

The result is `Moves`. -/
theorem copying_moves {x : Place} (hx : x.left ≠ 0) : (copying m K f e).Moves (sit x) :=
  ⟨copying_sit x, by simp [atEdge, copying, sit, hx]⟩

/-- The rank of a situation is the number of moves left.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `x`: the place

The result is the equation. -/
theorem copying_rank (x : Place) : (copying m K f e).base.rank (sit x) = x.left := by
  simp [copying, sit]

/-- The hierarchy ends: each move leads to a situation of lower rank, and the robot always has an
action.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place

The result is `OpenHier.Ok`. -/
theorem copying_ok : (copying m K f e).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := copying_hand hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    simp only [copying, List.map_cons, List.sum_cons]
    omega
  way i x up hh ht _ y hy := by
    obtain rfl := Finset.mem_singleton.1 hy
    have hx : x.left ≠ 0 := by simpa [copying] using ht
    simp only [copying, Place.next_left]
    omega
  act i x up hh ht a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    have hx : x.left ≠ 0 := by simpa [copying] using ht
    simp only [copying, copied_left]
    omega
  menu s hs he := by
    match s with
    | [] => exact absurd he (by simp [atEdge])
    | ⟨_, x⟩ :: up => exact ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩

/-- The numbers of the hierarchy make sense: weights are not negative, chances add up to 1, and so
on.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `hζ`, `hp`, `hω`: these numbers of the metric are positive
* `hf`: the power at the end is not negative

The result is `OpenHier.Sound`. -/
theorem copying_sound (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hf : ∀ x, 0 ≤ f x) :
    (copying m K f e).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp.le
  zeta := hζ
  humans _ := zero_lt_one
  aim i h x y a := by
    show Meas.NonNeg (if a = 0 then (0 : Meas ℝ ℝ) else Meas.pure 1)
    split
    · exact le_rfl
    · exact (Meas.isProb_pure (K := ℝ) (1 : ℝ)).1
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact zero_le_one
  handed s μ hμ := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := copying_hand hμ
    exact Meas.isProb_pure _
  rate := hω
  one_le_edge j s := (branching_sound (e := f) hζ hp hω hf).one_le_edge j s
  edge_pos s := by
    match s with
    | [] => exact zero_lt_one
    | ix :: _ => exact Real.rpow_pos_of_pos two_pos _

/-- Two such hierarchies are close to each other if their values at the end are.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions, the same in both (implicit)
* `f`, `f'`, `hf`: the powers at the end; they differ by at most `ε₀` bits
* `e`, `e'`, `he`: the long-term levels at the end; they differ by at most `ε₀` bits
* `ε₀`, `h0`: how much the values at the end differ, in bits; not negative
* `hζ`, `hη`: these numbers of the metric are not negative

The result is `Near` with equal chances and times. -/
theorem copying_near (hζ : 0 ≤ m.ζ) (hη : 0 ≤ m.η) (h0 : 0 ≤ ε₀) (hf : ∀ x, |f x - f' x| ≤ ε₀)
    (he : ∀ x, |e x - e' x| ≤ ε₀) : Near (copying m K f e) (copying m K f' e') 0 ε₀ := by
  have key : ∀ x : ℝ, Upto 0 x x := fun x => ⟨by simp, by simp⟩
  have h1 := branching_near (m := m) hζ hη h0 hf
  have h2 := branching_near (m := m) hζ hη h0 he
  refine ⟨rfl, rfl, fun s => Iff.rfl, fun s μ μ' h1 h2 a => ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => key _, fun _ _ _ _ _ _ _ _ _ => key _,
    fun _ _ _ _ _ _ _ => key _, fun j s => h1.edgeV j s, fun s => h2.edgeVL s⟩
  obtain rfl : μ = μ' := Option.some.inj (h1.symm.trans h2)
  rw [mul_zero]
  exact key _

/-- Every move takes the time 1.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `i`: the only model
* `x`, `a`: the place before the move and the action
* `y`, `hy`: time and place after the move; they can occur

The result is the equation. -/
theorem copying_time (i : Unit) (x : Place) (a : ℕ) (y : ℝ × Place)
    (hy : y ∈ (((copying m K f e).base.model i).moveLawOf x a).support) : y.1 = 1 := by
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]

/-- What the person can reach, before a move: 1 plus the term of the only waypoint, with the chance
that the robot helps.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`: the behaviour of the robot (implicit)
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem copying_V {x : Place} (hx : x.left ≠ 0) : (copying m K f e).V p () (sit x) =
    1 + termReal m.ζ (1 / m.p₀)
      ((∑ a ∈ Finset.range K, p (sit x) (a + 1)) * expFactor m.ωH 1) *
        (copying m K f e).V p () (sit (x.next true)) := by
  have h1 : ∑ a ∈ Finset.range (K + 1), p (sit x) a *
      Meas.expect ((copying m K f e).aimOf () () x (none, x.next true) a) (expFactor m.ωH) =
        (∑ a ∈ Finset.range K, p (sit x) (a + 1)) * expFactor m.ωH 1 := by
    rw [Finset.sum_range_succ', Finset.sum_mul]
    have h0 : (copying m K f e).aimOf () () x (none, x.next true) 0 = 0 := rfl
    rw [h0, Meas.expect_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => congrArg (p (sit x) (a + 1) * ·) ?_
    exact Meas.expect_pure _ _
  have h2 : ((copying m K f e).base.model ()).ways () x = {(none, x.next true)} := rfl
  have h3 : ((copying m K f e).base.model ()).wayW () (none, x.next true) = 1 := by
    simp [WayModel.wayW, copying]
  rw [sit, V_move copying_ok p () (copying_sit x) (by simp [copying, hx]), h2,
    Finset.sum_singleton, h3]
  exact congrArg (fun y => 1 + termReal m.ζ (1 / m.p₀) y *
    (copying m K f e).V p () (sit (x.next true))) h1

/-- A sum over all actions of a number that depends only on the next place: `K` times the number
after help plus the number after turning away.

* `K`: the number of helpful actions (implicit)
* `x`: the place before the move (implicit)
* `g`, `v`: the number is `g` of the value `v` of the next place

The result is the equation. -/
theorem copying_sum {x : Place} (g : ℝ → ℝ) (v : Place → ℝ) :
    ∑ a ∈ Finset.range (K + 1), g (v (x.copied a)) = K * g (v x.other) + g (v x.later) := by
  rw [Finset.sum_range_succ']
  have h : ∀ a ∈ Finset.range K, g (v (x.copied (a + 1))) = g (v x.other) := fun a _ => rfl
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rfl

/-- The chance that the robot helps, by the soft rule.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`, `hc`: the behaviour of the robot; it is consistent
* `hN`: the numbers of the hierarchy make sense
* `x`, `hx`: a place with at least one move left
* `a`, `ha`: the long-term count after turning away
* `b`, `hb`: the long-term count after help

The result is the equation. -/
theorem copying_lot (hN : (copying m K f e).Sound) (hc : (copying m K f e).Consistent p)
    {x : Place} (hx : x.left ≠ 0) {a b : ℝ} (ha : a = (copying m K f e).VL p (sit x.later))
    (hb : b = (copying m K f e).VL p (sit x.other)) :
    ∑ i ∈ Finset.range K, p (sit x) (i + 1) =
      K * b ^ (-(m.β / m.η)) / (K * b ^ (-(m.β / m.η)) + a ^ (-(m.β / m.η))) := by
  have hp := consistent_laws copying_ok hc
  have l0 : ∀ s, 0 < (copying m K f e).VL p s := fun s => VL_pos copying_ok hN hp s
  have h1 : ∀ i ∈ Finset.range K, p (sit x) (i + 1) = b ^ (-(m.β / m.η)) /
      (K * b ^ (-(m.β / m.η)) + a ^ (-(m.β / m.η))) := fun i hi => by
    have hi' : i + 1 ∈ Finset.range (K + 1) :=
      Finset.mem_range.2 (Nat.succ_lt_succ (Finset.mem_range.1 hi))
    have h2 := consistent_soft hc (copying_moves hx) (i + 1)
    have h3 : (copying m K f e).Q p (sit x) =
        fun c => levelL m.η ((copying m K f e).VL p (sit (x.copied c))) := by
      funext c
      rw [sit, Q_eq copying_ok]
      exact congrArg (levelL m.η) (Meas.expect_pure _ _)
    have h4 := softRule_level (t := Finset.range (K + 1)) (β := m.β) (η := m.η)
      (q := fun c => (copying m K f e).VL p (sit (x.copied c))) (fun c _ => l0 _) hi'
    rw [copying_sum (fun y => y ^ (-(m.β / m.η))) fun y => (copying m K f e).VL p (sit y),
      ← ha, ← hb] at h4
    rw [h2, h3]
    exact h4.trans (by rw [hb]; rfl)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc]

/-- The long-term count before a move, from the counts after turning away and after help.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`, `hc`: the behaviour of the robot; it is consistent
* `hN`: the numbers of the hierarchy make sense
* `x`, `hx`: a place with at least one move left
* `a`, `ha`: the long-term count after turning away
* `b`, `hb`: the long-term count after help

The result is the equation. -/
theorem copying_VL (hN : (copying m K f e).Sound) (hc : (copying m K f e).Consistent p)
    {x : Place} (hx : x.left ≠ 0) {a b : ℝ} (ha : a = (copying m K f e).VL p (sit x.later))
    (hb : b = (copying m K f e).VL p (sit x.other)) :
    (copying m K f e).VL p (sit x) =
      (2 : ℝ) ^ (-(m.η * (copying m K f e).P p (sit x))) * stayExp m.ωr 1 + expFactor m.ωr 1 *
        ((K * b ^ (1 - m.β / m.η) + a ^ (1 - m.β / m.η)) /
          (K * b ^ (-(m.β / m.η)) + a ^ (-(m.β / m.η)))) := by
  have hp := consistent_laws copying_ok hc
  have l0 : ∀ s, 0 < (copying m K f e).VL p s := fun s => VL_pos copying_ok hN hp s
  have h1 := VL_even copying_ok hc (copying_moves hx) (D := 1)
    (r := fun c => (copying m K f e).VL p (sit (x.copied c))) (fun c _ => l0 _)
    (fun c _ => Meas.expect_pure _ _) fun c _ => Meas.expect_pure _ _
  refine h1.trans (congrArg (_ + expFactor m.ωr 1 * ·) ?_)
  show (∑ c ∈ Finset.range (K + 1),
      (copying m K f e).VL p (sit (x.copied c)) ^ (1 - m.β / m.η)) /
    (∑ c ∈ Finset.range (K + 1),
      (copying m K f e).VL p (sit (x.copied c)) ^ (-(m.β / m.η))) = _
  rw [copying_sum (fun y => y ^ (1 - m.β / m.η)) fun y => (copying m K f e).VL p (sit y),
    copying_sum (fun y => y ^ (-(m.β / m.η))) fun y => (copying m K f e).VL p (sit y), ha, hb]

/-- If one of two exponents gets much larger than the other one, the logarithm of the sum of both
powers of two comes close to the larger exponent.

* `u`, `v`: the two exponents
* `h`: `u − v` tends to infinity

The result is the limit 0 of the difference. -/
theorem top_tends {u v : ℕ → ℝ} (h : Tendsto (fun j => u j - v j) atTop atTop) :
    Tendsto (fun j => Real.logb 2 ((2 : ℝ) ^ u j + (2 : ℝ) ^ v j) - u j) atTop (𝓝 0) := by
  have h1 := small_tends one_pos h
  have h3 : ContinuousAt (fun x : ℝ => Real.logb 2 (1 + x)) 0 :=
    ContinuousAt.div_const ((Real.continuousAt_log (by norm_num)).comp (by fun_prop)) _
  have h4 := h3.tendsto.comp h1
  rw [add_zero, Real.logb_one] at h4
  refine h4.congr fun j => ?_
  have h5 : (0 : ℝ) < 2 ^ u j := Real.rpow_pos_of_pos two_pos _
  have h6 : (0 : ℝ) < 2 ^ (-(1 * (u j - v j))) := Real.rpow_pos_of_pos two_pos _
  have e : (2 : ℝ) ^ u j + (2 : ℝ) ^ v j = 2 ^ u j * (1 + 2 ^ (-(1 * (u j - v j)))) := by
    rw [mul_add, mul_one, ← Real.rpow_add two_pos]
    ring_nf
  show Real.logb 2 (1 + 2 ^ (-(1 * (u j - v j)))) = _
  rw [e, Real.logb_mul h5.ne' (by positivity), Real.logb_rpow two_pos (by norm_num)]
  ring

/-- A power of a long-term count, written with its level in bits.

* `a`, `ha`: the count; positive
* `η`, `hη`: the exponent of the level; not 0
* `s`: the exponent of the power

The result is the equation. -/
theorem rpow_level {a η : ℝ} (ha : 0 < a) (hη : η ≠ 0) (s : ℝ) :
    a ^ s = (2 : ℝ) ^ (-(s * η) * levelL η a) := by
  rw [levelL, show -(s * η) * (-(1 / η) * Real.logb 2 a) = Real.logb 2 a * s by field_simp,
    Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) ha]

/-- The number `x` of bits in the world number `j`: `log₂ K / (β − η/2)` with `K = j + 2` helpful
actions. By so much one turning away raises the long-term level at the end.

* `m`: the numbers of the metric
* `j`: the number of the world

The result is a number of bits. -/
noncomputable def gapAt (m : MetricPar) (j : ℕ) : ℝ :=
  Real.logb 2 ((j + 2 : ℕ) : ℝ) / (m.β - m.η / 2)

/-- This number tends to infinity.

* `m`: the numbers of the metric (implicit)
* `h`: the denominator is positive

The result is the limit. -/
theorem gapAt_tends (h : m.η / 2 < m.β) : Tendsto (gapAt m) atTop atTop := by
  have h1 : Tendsto (fun j : ℕ => ((j + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have h2 := (Real.tendsto_log_atTop.comp h1).atTop_div_const (Real.log_pos one_lt_two)
  exact h2.atTop_div_const (sub_pos.2 h)

/-- This number is not negative.

* `m`: the numbers of the metric (implicit)
* `h`: the denominator is positive
* `j`: the number of the world

The result is the inequality. -/
theorem gapAt_nonneg (h : m.η / 2 < m.β) (j : ℕ) : 0 ≤ gapAt m j :=
  div_nonneg (Real.logb_nonneg one_lt_two (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]))
    (sub_pos.2 h).le

/-- **The world number `j`**: the robot has `j + 2` helpful actions, and at the end the power is `d
σ + (B + r) x` and the long-term level `c σ + r x`, where `σ` is the side, `r` says how often the
robot has turned away, and `x = gapAt m j`.

* `m`: the numbers of the metric
* `B`: the fixed number in the power at the end
* `d`, `c`: the part of the power and of the long-term level at the end that depends on the side
* `j`: the number of the world

The result is a hierarchy with values at its edge. -/
noncomputable def copyAt (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) (j : ℕ) :
    OpenHier Unit Unit ℕ Unit PlaceSt :=
  copying m (j + 2) (fun x => d x.side + (B + x.away) * gapAt m j)
    fun x => c x.side + x.away * gapAt m j

/-- The limit of the long-term level in bits, without the terms that grow with `j`: at the end `c`,
and before a move `t` times the level after it on the same side minus `t − 1` times the level on the
other side, with `t = β/η`, plus a constant for the discount.

* `m`: the numbers of the metric
* `c`: the part of the long-term level at the end that depends on the side

The result is a number of bits for each number of moves and each side. -/
noncomputable def mixBits (m : MetricPar) (c : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, σ => c σ
  | k + 1, σ => mixBits m c k σ + (m.β / m.η - 1) * (mixBits m c k σ - mixBits m c k (!σ)) -
      1 / m.η * Real.logb 2 (expFactor m.ωr 1)

/-- The limit of the power in bits, without the terms that grow with `j`: at the end `d`, and before
a move the power after it, minus `β` times the difference of the long-term levels on the two sides,
plus a constant.

* `m`: the numbers of the metric
* `d`, `c`: the part of the power and of the long-term level at the end that depends on the side

The result is a number of bits for each number of moves and each side. -/
noncomputable def lotBits (m : MetricPar) (d c : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, σ => d σ
  | k + 1, σ => lotBits m d c k σ - m.β * (mixBits m c k σ - mixBits m c k (!σ)) + pathBits m

/-- The chance of help in this example, written as the chance of the first one of two actions: the
`K` equal actions act like one action whose level is higher by `log₂ K / β`.

* `m`: the numbers of the metric (implicit)
* `K`, `hK`: the number of helpful actions; positive
* `a`, `ha`: the long-term count after turning away; positive
* `b`, `hb`: the long-term count after help; positive
* `hη`, `hβ`: these numbers of the metric are positive

The result is the equation. -/
theorem lot_first {K a b : ℝ} (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hη : 0 < m.η)
    (hβ : 0 < m.β) : K * b ^ (-(m.β / m.η)) / (K * b ^ (-(m.β / m.η)) + a ^ (-(m.β / m.η))) =
      firstChance m.β (levelL m.η b + Real.logb 2 K / m.β) (levelL m.η a) := by
  have e : -(-(m.β / m.η) * m.η) = m.β := by field_simp
  have h1 : K * b ^ (-(m.β / m.η)) = 2 ^ (m.β * (levelL m.η b + Real.logb 2 K / m.β)) := by
    rw [rpow_level hb hη.ne', e, mul_add, Real.rpow_add two_pos, mul_div_cancel₀ _ hβ.ne',
      Real.rpow_logb two_pos (by norm_num) hK, mul_comm K]
  rw [firstChance, h1, rpow_level ha hη.ne', e]

/-- The numbers of these hierarchies make sense.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hp₀`, `hω`: these numbers of the metric are positive
* `h`: the denominator in `gapAt` is positive
* `B`, `hB`: the fixed number in the power at the end; not negative
* `d`, `c`, `hd`: the parts of power and long-term level at the end that depend on the side; the
  first one is not negative
* `j`: the number of the world

The result is `OpenHier.Sound`. -/
theorem copyAt_sound (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h : m.η / 2 < m.β) {B : ℝ}
    (hB : 0 ≤ B) {d c : Bool → ℝ} (hd : ∀ σ, 0 ≤ d σ) (j : ℕ) : (copyAt m B d c j).Sound :=
  copying_sound hζ hp₀ hω fun _ => add_nonneg (hd _)
    (mul_nonneg (add_nonneg hB (Nat.cast_nonneg _)) (gapAt_nonneg h j))

/-- The long-term level before a move, with all counts written as powers of two.

* `m`: the numbers of the metric (implicit)
* `K`, `hK`: the number of helpful actions; positive
* `a`, `ha`: the long-term count after turning away; positive
* `b`, `hb`: the long-term count after help; positive
* `s`, `hs`: the weight of the time of the move; positive
* `g`, `hg`: the discount for the time of the move; positive
* `hη`: the exponent of the level is positive
* `P`: the present power

The result is the equation. -/
theorem mix_level {K a b g s : ℝ} (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hg : 0 < g) (hη : 0 < m.η) (P : ℝ) :
    levelL m.η ((2 : ℝ) ^ (-(m.η * P)) * s + g *
      ((K * b ^ (1 - m.β / m.η) + a ^ (1 - m.β / m.η)) /
        (K * b ^ (-(m.β / m.η)) + a ^ (-(m.β / m.η))))) =
      -(1 / m.η) * Real.logb 2 ((2 : ℝ) ^ (Real.logb 2 g +
        (Real.logb 2 ((2 : ℝ) ^ (Real.logb 2 K + (m.β - m.η) * levelL m.η b) +
            (2 : ℝ) ^ ((m.β - m.η) * levelL m.η a)) -
          Real.logb 2 ((2 : ℝ) ^ (m.β * levelL m.η a) +
            (2 : ℝ) ^ (Real.logb 2 K + m.β * levelL m.η b)))) +
        (2 : ℝ) ^ (Real.logb 2 s - m.η * P)) := by
  have e1 : -(-(m.β / m.η) * m.η) = m.β := by field_simp
  have e2 : -((1 - m.β / m.η) * m.η) = m.β - m.η := by
    field_simp
    ring
  have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
  have l0 : ∀ {y : ℝ}, 0 < y → (2 : ℝ) ^ Real.logb 2 y = y := fun hy =>
    Real.rpow_logb two_pos (by norm_num) hy
  rw [levelL, rpow_level ha hη.ne', rpow_level hb hη.ne', rpow_level ha hη.ne' (-(m.β / m.η)),
    rpow_level hb hη.ne' (-(m.β / m.η)), e1, e2, Real.rpow_add two_pos (Real.logb 2 g),
    Real.rpow_sub two_pos, Real.rpow_sub two_pos, l0 hg, l0 hs, l0 (add_pos (u0 _) (u0 _)),
    l0 (add_pos (u0 _) (u0 _)), Real.rpow_add two_pos (Real.logb 2 K),
    Real.rpow_add two_pos (Real.logb 2 K), l0 hK, Real.rpow_neg two_pos.le]
  refine congrArg (fun y => -(1 / m.η) * Real.logb 2 y) ?_
  rw [add_comm, add_comm (K * (2 : ℝ) ^ (m.β * levelL m.η b)), inv_mul_eq_div]

/-- The power of the person before a move, from their power after it and the chance of help.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`, `hc`: the behaviour of the robot; it is consistent
* `hN`: the numbers of the hierarchy make sense
* `hζ`, `hη`, `hβ`, `hK`: these numbers are positive
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem copy_power (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β) (hK : 0 < K)
    (hN : (copying m K f e).Sound) (hc : (copying m K f e).Consistent p) {x : Place}
    (hx : x.left ≠ 0) : levelI m.ζ ((copying m K f e).V p () (sit x)) =
      levelI m.ζ (1 + pathFactor m * (2 : ℝ) ^ (m.ζ *
        (levelI m.ζ ((copying m K f e).V p () (sit (x.next true))) + Real.logb 2 (firstChance m.β
          (levelL m.η ((copying m K f e).VL p (sit x.other)) + Real.logb 2 K / m.β)
            (levelL m.η ((copying m K f e).VL p (sit x.later))))))) := by
  have hp := consistent_laws copying_ok hc
  have l0 : ∀ s, 0 < (copying m K f e).VL p s := fun s => VL_pos copying_ok hN hp s
  have v0 : 0 < (copying m K f e).V p () (sit (x.next true)) :=
    zero_lt_one.trans_le (one_le_V copying_ok hN hp () _)
  have h1 := (firstChance_mem m.β (levelL m.η ((copying m K f e).VL p (sit x.other)) +
    Real.logb 2 K / m.β) (levelL m.η ((copying m K f e).VL p (sit x.later)))).1
  have hE : 0 < expFactor m.ωH 1 := Real.exp_pos _
  have h2 := two_rpow_levelI hζ.ne' v0
  have h3 : ∀ y : ℝ, 0 < y → (2 : ℝ) ^ (m.ζ * Real.logb 2 y) = y ^ m.ζ := fun y hy => by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hy]
  rw [mul_add, Real.rpow_add two_pos, h2, h3 _ h1, copying_V hx, copying_lot hN hc hx rfl rfl,
    lot_first (Nat.cast_pos.2 hK) (l0 _) (l0 _) hη hβ, termReal, pathFactor,
    Real.mul_rpow h1.le hE.le]
  refine congrArg (fun y => levelI m.ζ (1 + y)) ?_
  ring

/-- **One move, for the power**: if the levels after the move have limits in bits, once the terms
are left out that grow with `g`, the power after the move plus the bits of the chance of help have
the limit `I − β (Y − Z)`.

* `η`, `β`, `hη`, `hβ`: the exponent of the level and the softness; positive
* `g`, `hg`: the sequence tends to infinity
* `κ`, `hκ`: the bits of the number of helpful actions, `(β − η/2) g`
* `i`, `a`, `I`, `hi`: the power after help, the factor of `g` in it, and its limit without this
  term
* `y`, `r`, `Y`, `hy`: the level after turning away, the factor `r + 1` of `g` in it, and its limit
  without this term
* `z`, `Z`, `hz`: the level after help and its limit without `r g`

The result is the limit. -/
theorem lot_step {η β a r I Y Z : ℝ} (hη : 0 < η) (hβ : 0 < β) {g κ i y z : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) (hκ : ∀ j, κ j = (β - η / 2) * g j)
    (hi : Tendsto (fun j => i j - a * g j) atTop (𝓝 I))
    (hy : Tendsto (fun j => y j - (r + 1) * g j) atTop (𝓝 Y))
    (hz : Tendsto (fun j => z j - r * g j) atTop (𝓝 Z)) :
    Tendsto (fun j => i j + Real.logb 2 (firstChance β (z j + κ j / β) (y j)) -
      (a - η / 2) * g j) atTop (𝓝 (I - β * (Y - Z))) := by
  have h1 : Tendsto (fun j => y j - (z j + κ j / β)) atTop atTop := by
    refine ((hy.sub hz).add_atTop (hg.const_mul_atTop (by positivity : 0 < η / (2 * β)))).congr
      fun j => ?_
    rw [hκ]
    field_simp
    ring
  have h2 := (hi.add (firstChance_tends hβ h1)).sub ((hy.sub hz).const_mul β)
  rw [add_zero] at h2
  refine h2.congr fun j => ?_
  rw [hκ]
  field_simp
  ring

/-- **One move, for the long-term level**: if the levels after the move and the present power have
limits in bits, once the terms are left out that grow with `g`, the level before the move has the
limit `Y + (β/η − 1) (Y − Z)`, up to the constant for the discount.

* `η`, `β`, `hη`: the exponent of the level and the softness; the first one is positive
* `g`, `hg`: the sequence tends to infinity
* `κ`, `hκ`: the bits of the number of helpful actions, `(β − η/2) g`
* `w`, `b`, `W`, `hw`: the present power, the factor of `g` in it, and its limit without this term
* `hb`: the present power grows so fast that its own count does not matter
* `y`, `r`, `Y`, `hy`: the level after turning away, the factor `r + 1` of `g` in it, and its limit
  without this term
* `z`, `Z`, `hz`: the level after help and its limit without `r g`
* `δ`, `s`: the discount for the time of the move and the weight of this time

The result is the limit. -/
theorem mix_step {η β r b δ s W Y Z : ℝ} (hη : 0 < η) {g κ w y z : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) (hκ : ∀ j, κ j = (β - η / 2) * g j) (hb : r + 1 / 2 < b)
    (hw : Tendsto (fun j => w j - b * g j) atTop (𝓝 W))
    (hy : Tendsto (fun j => y j - (r + 1) * g j) atTop (𝓝 Y))
    (hz : Tendsto (fun j => z j - r * g j) atTop (𝓝 Z)) :
    Tendsto (fun j => -(1 / η) * Real.logb 2 ((2 : ℝ) ^ (Real.logb 2 δ +
        (Real.logb 2 ((2 : ℝ) ^ (κ j + (β - η) * z j) + (2 : ℝ) ^ ((β - η) * y j)) -
          Real.logb 2 ((2 : ℝ) ^ (β * y j) + (2 : ℝ) ^ (κ j + β * z j)))) +
        (2 : ℝ) ^ (Real.logb 2 s - η * w j)) - (r + 1 / 2) * g j) atTop
      (𝓝 (Y + (β / η - 1) * (Y - Z) - 1 / η * Real.logb 2 δ)) := by
  have h0 : Tendsto (fun j => η / 2 * g j) atTop atTop := hg.const_mul_atTop (half_pos hη)
  have h1 := top_tends (u := fun j => κ j + (β - η) * z j) (v := fun j => (β - η) * y j) (by
    refine (((hy.sub hz).const_mul (-(β - η))).add_atTop h0).congr fun j => ?_
    rw [hκ]
    ring)
  have h2 := top_tends (u := fun j => β * y j) (v := fun j => κ j + β * z j) (by
    refine (((hy.sub hz).const_mul β).add_atTop h0).congr fun j => ?_
    rw [hκ]
    ring)
  set N : ℕ → ℝ := fun j => Real.logb 2 ((2 : ℝ) ^ (κ j + (β - η) * z j) +
    (2 : ℝ) ^ ((β - η) * y j)) with eN
  set D : ℕ → ℝ := fun j => Real.logb 2 ((2 : ℝ) ^ (β * y j) + (2 : ℝ) ^ (κ j + β * z j)) with eD
  have h3 : Tendsto (fun j => N j - D j + η * (r + 1 / 2) * g j) atTop
      (𝓝 ((β - η) * Z - β * Y)) := by
    have := (h1.sub h2).add ((hz.const_mul (β - η)).sub (hy.const_mul β))
    rw [sub_zero, zero_add] at this
    refine this.congr fun j => ?_
    simp only [eN, eD, hκ]
    ring
  have h4 := top_tends (u := fun j => Real.logb 2 δ + (N j - D j))
    (v := fun j => Real.logb 2 s - η * w j) (by
      refine (((h3.add (hw.const_mul η)).const_add (Real.logb 2 δ - Real.logb 2 s)).add_atTop
        (hg.const_mul_atTop (mul_pos hη (sub_pos.2 hb)))).congr fun j => ?_
      ring)
  have h5 := (h4.add (h3.const_add (Real.logb 2 δ))).const_mul (-(1 / η))
  rw [zero_add] at h5
  have e : -(1 / η) * (Real.logb 2 δ + ((β - η) * Z - β * Y)) =
      Y + (β / η - 1) * (Y - Z) - 1 / η * Real.logb 2 δ := by
    field_simp
    ring
  rw [e] at h5
  refine h5.congr fun j => ?_
  field_simp
  ring

/-- With one person, the power is the level of what this person can reach.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`: the behaviour of the robot (implicit)
* `hξ`: the exponent for the persons is not 0
* `s`: the situation

The result is the equation. -/
theorem copying_P (hξ : m.ξ ≠ 0) (s : Sit Unit PlaceSt) :
    (copying m K f e).P p s = levelI m.ζ ((copying m K f e).V p () s) := by
  show levelP m.ξ (fun _ : Unit => (1 : ℝ)) (fun _ => levelI m.ζ ((copying m K f e).V p () s)) = _
  rw [levelP, Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- At the end, power and long-term level are the given numbers.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`: the behaviour of the robot (implicit)
* `x`, `hx`: a place without moves left
* `hζ`, `hη`: these numbers of the metric are not 0

The result is the pair of both equations. -/
theorem copying_edge {x : Place} (hζ : m.ζ ≠ 0) (hη : m.η ≠ 0) (hx : x.left = 0) :
    levelI m.ζ ((copying m K f e).V p () (sit x)) = f x ∧
      levelL m.η ((copying m K f e).VL p (sit x)) = e x := by
  have h1 : (copying m K f e).base.atEdge (sit x) = true := by simp [atEdge, copying, sit, hx]
  constructor
  · rw [V_edge p () (copying_sit x) h1]
    show levelI m.ζ ((2 : ℝ) ^ (m.ζ * f x)) = _
    rw [levelI, Real.logb_rpow two_pos (by norm_num)]
    field_simp
  · rw [VL_edge p (copying_sit x) h1]
    show levelL m.η ((2 : ℝ) ^ (-(m.η * e x))) = _
    rw [levelL, Real.logb_rpow two_pos (by norm_num)]
    field_simp

/-- The long-term level before a move, from the levels after it and the present power, with all
counts written as powers of two.

* `m`: the numbers of the metric (implicit)
* `K`: the number of helpful actions (implicit)
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`, `hc`: the behaviour of the robot; it is consistent
* `hN`: the numbers of the hierarchy make sense
* `hξ`, `hη`, `hω`, `hK`: these numbers are positive
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem copy_long (hξ : 0 < m.ξ) (hη : 0 < m.η) (hω : 0 < m.ωr) (hK : 0 < K)
    (hN : (copying m K f e).Sound) (hc : (copying m K f e).Consistent p) {x : Place}
    (hx : x.left ≠ 0) : levelL m.η ((copying m K f e).VL p (sit x)) =
      -(1 / m.η) * Real.logb 2 ((2 : ℝ) ^ (Real.logb 2 (expFactor m.ωr 1) +
        (Real.logb 2 ((2 : ℝ) ^ (Real.logb 2 K + (m.β - m.η) *
            levelL m.η ((copying m K f e).VL p (sit x.other))) +
            (2 : ℝ) ^ ((m.β - m.η) * levelL m.η ((copying m K f e).VL p (sit x.later)))) -
          Real.logb 2 ((2 : ℝ) ^ (m.β * levelL m.η ((copying m K f e).VL p (sit x.later))) +
            (2 : ℝ) ^ (Real.logb 2 K +
              m.β * levelL m.η ((copying m K f e).VL p (sit x.other)))))) +
        (2 : ℝ) ^ (Real.logb 2 (stayExp m.ωr 1) -
          m.η * levelI m.ζ ((copying m K f e).V p () (sit x)))) := by
  have hp := consistent_laws copying_ok hc
  have l0 : ∀ s, 0 < (copying m K f e).VL p s := fun s => VL_pos copying_ok hN hp s
  have s0 : 0 < stayExp m.ωr 1 := div_pos (sub_pos.2 (by
    rw [expFactor, mul_one, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_lt_zero.2 hω))) hω
  rw [copying_VL hN hc hx rfl rfl, copying_P hξ.ne']
  exact mix_level (Nat.cast_pos.2 hK) (l0 _) (l0 _) s0 (Real.exp_pos _) hη _

/-- **The limits**: with `k` moves left, power and long-term level without the terms that grow with
`j` tend to `lotBits` and `mixBits`. The proof goes by induction over `k`, with `lot_step` and
`mix_step`.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `hβ`: `η < β`
* `n`, `B`, `hB`: the largest number of moves, and a number `B` above `n (1 + η)`
* `d`, `c`, `hd`: the parts of power and long-term level at the end that depend on the side; the
  first one is not negative
* `p`, `hp`: a consistent behaviour of the robot in each world
* `k`: the number of moves left, at most `n`

The result is the pair of both limits, for each side and each number of times that the robot has
turned away. -/
theorem copy_tends (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : m.η < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {B : ℝ} {n : ℕ} (hB : n * (1 + m.η) < B) {d c : Bool → ℝ}
    (hd : ∀ σ, 0 ≤ d σ) {p : ℕ → Sit Unit PlaceSt → ℕ → ℝ}
    (hp : ∀ j, (copyAt m B d c j).Consistent (p j)) : ∀ k ≤ n, ∀ (σ : Bool) (T : ℕ),
    Tendsto (fun j => levelI m.ζ ((copyAt m B d c j).V (p j) () (sit ⟨k, σ, T⟩)) -
        (B + T - k * (m.η / 2)) * gapAt m j) atTop (𝓝 (lotBits m d c k σ)) ∧
      Tendsto (fun j => levelL m.η ((copyAt m B d c j).VL (p j) (sit ⟨k, σ, T⟩)) -
        (T + k / 2) * gapAt m j) atTop (𝓝 (mixBits m c k σ))
  | 0, _, σ, T => by
    have h1 : ∀ j, levelI m.ζ ((copyAt m B d c j).V (p j) () (sit ⟨0, σ, T⟩)) -
        (B + T - (0 : ℕ) * (m.η / 2)) * gapAt m j = d σ := fun j => by
      rw [copyAt, (copying_edge hζ.ne' hη.ne' rfl).1]
      simp
    have h2 : ∀ j, levelL m.η ((copyAt m B d c j).VL (p j) (sit ⟨0, σ, T⟩)) -
        (T + (0 : ℕ) / 2) * gapAt m j = c σ := fun j => by
      rw [copyAt, (copying_edge hζ.ne' hη.ne' rfl).2]
      simp
    simp only [h1, h2, lotBits, mixBits]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | k + 1, hk, σ, T => by
    have hβ0 : 0 < m.β := hη.trans hβ
    have hh : m.η / 2 < m.β := (half_lt_self hη).trans hβ
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hB0 : 0 ≤ B := (mul_nonneg hn (by linarith)).trans hB.le
    have hS : ∀ j, (copyAt m B d c j).Sound := copyAt_sound hζ hp₀ hω hh hB0 hd
    have hg := gapAt_tends hh
    have hκ : ∀ j, Real.logb 2 ((j + 2 : ℕ) : ℝ) = (m.β - m.η / 2) * gapAt m j := fun j => by
      rw [gapAt, mul_div_cancel₀ _ (sub_pos.2 hh).ne']
    obtain ⟨hi, -⟩ := copy_tends hζ hξ hη hβ hp₀ hω hB hd hp k (Nat.le_of_succ_le hk) σ T
    obtain ⟨-, hy⟩ := copy_tends hζ hξ hη hβ hp₀ hω hB hd hp k (Nat.le_of_succ_le hk) σ (T + 1)
    obtain ⟨-, hz⟩ := copy_tends hζ hξ hη hβ hp₀ hω hB hd hp k (Nat.le_of_succ_le hk) (!σ) T
    have hk' : ((k : ℝ) + 1) * (1 + m.η) ≤ n * (1 + m.η) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hT : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    set i : ℕ → ℝ := fun j => levelI m.ζ ((copyAt m B d c j).V (p j) () (sit ⟨k, σ, T⟩)) with ei
    set y : ℕ → ℝ := fun j => levelL m.η ((copyAt m B d c j).VL (p j) (sit ⟨k, σ, T + 1⟩)) with ey
    set z : ℕ → ℝ := fun j => levelL m.η ((copyAt m B d c j).VL (p j) (sit ⟨k, !σ, T⟩)) with ez
    have hy' : Tendsto (fun j => y j - ((T + k / 2 : ℝ) + 1) * gapAt m j) atTop
        (𝓝 (mixBits m c k σ)) := by
      refine hy.congr fun j => ?_
      push_cast
      ring
    have h1 := lot_step hη hβ0 hg hκ hi hy' hz
    have h2 : Tendsto (fun j => i j + Real.logb 2 (firstChance m.β
        (z j + Real.logb 2 ((j + 2 : ℕ) : ℝ) / m.β) (y j))) atTop atTop := by
      have c1 : 0 < B + T - k * (m.η / 2) - m.η / 2 := by nlinarith
      refine (h1.add_atTop (hg.const_mul_atTop c1)).congr fun j => ?_
      ring
    have h3 := level_tends (A := pathFactor m) (mul_pos
      (Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)) hζ h2
    have h4 := h1.add h3
    have hw : Tendsto (fun j => levelI m.ζ ((copyAt m B d c j).V (p j) () (sit ⟨k + 1, σ, T⟩)) -
        (B + T - (k + 1 : ℕ) * (m.η / 2)) * gapAt m j) atTop (𝓝 (lotBits m d c (k + 1) σ)) := by
      refine h4.congr fun j => ?_
      have h5 := copy_power hζ hη hβ0 (Nat.succ_pos (j + 1)) (hS j) (hp j)
        (x := ⟨k + 1, σ, T⟩) (Nat.succ_ne_zero k)
      have h6 : levelI m.ζ ((copyAt m B d c j).V (p j) () (sit ⟨k + 1, σ, T⟩)) =
          levelI m.ζ (1 + pathFactor m * (2 : ℝ) ^ (m.ζ * (i j + Real.logb 2 (firstChance m.β
            (z j + Real.logb 2 ((j + 2 : ℕ) : ℝ) / m.β) (y j))))) := h5
      rw [h6]
      push_cast
      ring
    refine ⟨hw, ?_⟩
    have c2 : (T + k / 2 : ℝ) + 1 / 2 < B + T - (k + 1 : ℕ) * (m.η / 2) := by
      push_cast
      nlinarith
    have h7 := mix_step (δ := expFactor m.ωr 1) (s := stayExp m.ωr 1) hη hg hκ c2 hw hy' hz
    refine h7.congr fun j => ?_
    have h8 := copy_long hξ hη hω (Nat.succ_pos (j + 1)) (hS j) (hp j) (x := ⟨k + 1, σ, T⟩)
      (Nat.succ_ne_zero k)
    refine congrArg₂ (· - ·) h8.symm ?_
    push_cast
    ring

/-- **The error of the long-term level grows by the factor `2β/η − 1` with every move.**

* `m`: the numbers of the metric (implicit)
* `c`, `c'`, `ε`, `h`: the levels at the end in two worlds; they differ by `ε` on the side `true`
  and by `−ε` on the side `false`
* `n`: the number of moves left
* `σ`: the side

The result is the equation. -/
theorem mixBits_sub {c c' : Bool → ℝ} {ε : ℝ} (h : ∀ σ, c' σ - c σ = cond σ ε (-ε)) :
    ∀ n σ, mixBits m c' n σ - mixBits m c n σ = (2 * m.β / m.η - 1) ^ n * cond σ ε (-ε)
  | 0, σ => by simpa [mixBits] using h σ
  | n + 1, σ => by
    have h1 := mixBits_sub h n σ
    have h2 := mixBits_sub h n (!σ)
    have h3 : cond (!σ) ε (-ε) = -cond σ ε (-ε) := by cases σ <;> simp
    rw [h3] at h2
    simp only [mixBits, pow_succ]
    linear_combination (m.β / m.η) * h1 - (m.β / m.η - 1) * h2

/-- **The error of the power** adds `2β` times the error of the long-term level with every move.

* `m`: the numbers of the metric (implicit)
* `hη`, `hβ`: `0 < η < β`
* `d`, `d'`, `hd`: the powers at the end in the two worlds; they differ by `ε` on the side `true`
  and by `−ε` on the side `false`, the other way round than the levels
* `c`, `c'`, `ε`, `h`: the levels at the end in the two worlds
* `n`: the number of moves left
* `σ`: the side

The result is the equation. -/
theorem lotBits_sub (hη : 0 < m.η) (hβ : m.η < m.β) {d d' c c' : Bool → ℝ} {ε : ℝ}
    (h : ∀ σ, c' σ - c σ = cond σ ε (-ε)) (hd : ∀ σ, d σ - d' σ = cond σ ε (-ε)) :
    ∀ n σ, lotBits m d c n σ - lotBits m d' c' n σ =
      (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) * ((2 * m.β / m.η - 1) ^ n - 1)) * cond σ ε (-ε)
  | 0, σ => by simpa [lotBits] using hd σ
  | n + 1, σ => by
    have h1 := mixBits_sub (m := m) h n σ
    have h2 := mixBits_sub (m := m) h n (!σ)
    have h3 : cond (!σ) ε (-ε) = -cond σ ε (-ε) := by cases σ <;> simp
    have h4 := lotBits_sub hη hβ h hd n σ
    have h6 : 1 < m.β / m.η := (one_lt_div hη).2 hβ
    have h5 : 2 * m.β / (2 * m.β / m.η - 1 - 1) * (2 * m.β / m.η - 1 - 1) = 2 * m.β :=
      div_mul_cancel₀ _ (by rw [mul_div_assoc]; linarith)
    rw [h3] at h2
    simp only [lotBits, pow_succ]
    linear_combination h4 + m.β * h1 - m.β * h2 -
      (2 * m.β / m.η - 1) ^ n * cond σ ε (-ε) * h5

/-- In each of these worlds there is a consistent behaviour of the robot.

* `m`: the numbers of the metric (implicit)
* `B`: the fixed number in the power at the end
* `d`, `c`: the part of the power and of the long-term level at the end that depends on the side

The result: a list of behaviours, one for each world. -/
theorem copyAt_policy (B : ℝ) (d c : Bool → ℝ) :
    ∃ p : ℕ → Sit Unit PlaceSt → ℕ → ℝ, ∀ j, (copyAt m B d c j).Consistent (p j) := by
  have h : ∀ j, ∃ p, (copyAt m B d c j).Consistent p := fun j =>
    (consistent_exactly_one (N := copyAt m B d c j) copying_ok).imp fun _ h => h.1
  exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

/-- The differences of long-term level and power between two such worlds have the limits that the
numbers in bits have.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `hβ`: `η < β`
* `n`, `B`, `hB`: the number of moves left, and a number `B` above `n (1 + η)`
* `d`, `d'`, `hd`, `hd'`: the part of the power at the end that depends on the side, in the two
  worlds; not negative
* `c`, `c'`: the part of the long-term level at the end that depends on the side
* `p`, `p'`, `hp`, `hp'`: a consistent behaviour of the robot in each world
* `σ`: the side

The result is the pair of both limits. -/
theorem copy_apart (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : m.η < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {B : ℝ} {n : ℕ} (hB : n * (1 + m.η) < B)
    {d d' c c' : Bool → ℝ} (hd : ∀ σ, 0 ≤ d σ) (hd' : ∀ σ, 0 ≤ d' σ)
    {p p' : ℕ → Sit Unit PlaceSt → ℕ → ℝ} (hp : ∀ j, (copyAt m B d c j).Consistent (p j))
    (hp' : ∀ j, (copyAt m B d' c' j).Consistent (p' j)) (σ : Bool) :
    Tendsto (fun j => (copyAt m B d' c' j).L (p' j) (sit ⟨n, σ, 0⟩) -
      (copyAt m B d c j).L (p j) (sit ⟨n, σ, 0⟩)) atTop
        (𝓝 (mixBits m c' n σ - mixBits m c n σ)) ∧
    Tendsto (fun j => (copyAt m B d c j).P (p j) (sit ⟨n, σ, 0⟩) -
      (copyAt m B d' c' j).P (p' j) (sit ⟨n, σ, 0⟩)) atTop
        (𝓝 (lotBits m d c n σ - lotBits m d' c' n σ)) := by
  obtain ⟨h1, h2⟩ := copy_tends hζ hξ hη hβ hp₀ hω hB hd hp n le_rfl σ 0
  obtain ⟨h1', h2'⟩ := copy_tends hζ hξ hη hβ hp₀ hω hB hd' hp' n le_rfl σ 0
  constructor
  · refine (h2'.sub h2).congr fun j => ?_
    rw [sub_sub_sub_cancel_right, L_eq, L_eq]
    rfl
  · refine (h1.sub h1').congr fun j => ?_
    rw [sub_sub_sub_cancel_right, copyAt, copyAt, copying_P hξ.ne', copying_P hξ.ne']

/-- The two worlds of the example: their values at the end differ by `ε₀` on one side and by `−ε₀`
on the other one.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `hβ`: `η < β`
* `B`, `hB`: the fixed number in the power at the end; not negative
* `ε₀`, `h0`: how much the values at the end differ, in bits; not negative
* `j`: the number of the world

The result: they are close to each other, their numbers make sense, and the long-term counts at the
edge differ by at most `η ε₀` bits. -/
theorem copy_pair (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : m.η < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {B : ℝ} (hB : 0 ≤ B) (h0 : 0 ≤ ε₀) (j : ℕ) :
    Near (copyAt m B (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀) j)
        (copyAt m B (fun σ => cond σ 0 ε₀) (fun σ => cond σ ε₀ 0) j) 0 ε₀ ∧
      (copyAt m B (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀) j).Sound ∧
      (copyAt m B (fun σ => cond σ 0 ε₀) (fun σ => cond σ ε₀ 0) j).Sound ∧
      ∀ s, Upto (m.η * ε₀) ((copyAt m B (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀) j).edgeVL s)
        ((copyAt m B (fun σ => cond σ 0 ε₀) (fun σ => cond σ ε₀ 0) j).edgeVL s) := by
  have hh : m.η / 2 < m.β := (half_lt_self hη).trans hβ
  have hc : ∀ σ : Bool, 0 ≤ cond σ 0 ε₀ := fun σ => by cases σ <;> simp [h0]
  have hc' : ∀ σ : Bool, 0 ≤ cond σ ε₀ 0 := fun σ => by cases σ <;> simp [h0]
  have hb : ∀ σ : Bool, |cond σ ε₀ 0 - cond σ 0 ε₀| ≤ ε₀ := fun σ => by
    cases σ <;> simp [abs_of_nonneg h0]
  have hf : ∀ x : Place, |(cond x.side ε₀ 0 + (B + x.away) * gapAt m j) -
      (cond x.side 0 ε₀ + (B + x.away) * gapAt m j)| ≤ ε₀ := fun x => by
    rw [add_sub_add_right_eq_sub]
    exact hb _
  have he : ∀ x : Place, |(cond x.side 0 ε₀ + x.away * gapAt m j) -
      (cond x.side ε₀ 0 + x.away * gapAt m j)| ≤ ε₀ := fun x => by
    rw [add_sub_add_right_eq_sub, abs_sub_comm]
    exact hb _
  refine ⟨?_, copyAt_sound (d := fun σ => cond σ ε₀ 0) hζ hp₀ hω hh hB hc' j,
    copyAt_sound (d := fun σ => cond σ 0 ε₀) hζ hp₀ hω hh hB hc j, ?_⟩
  · unfold copyAt
    exact copying_near hζ.le hη.le h0 hf he
  · intro s
    exact branching_edge (m := m) (e := fun x => cond x.side 0 ε₀ + x.away * gapAt m j)
      (e' := fun x => cond x.side ε₀ 0 + x.away * gapAt m j) hη.le he h0 s

/-- **With many equal actions, the errors can come as close as one likes to `g^n ε₀` bits for the
long-term level and to `(1 + 2β/(g − 1) (g^n − 1)) ε₀` bits for the power, with `g = 2β/η − 1`**, in
the same two hierarchies, and although every move takes the time 1.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `hβ`: `η < β`
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `n`: the number of moves left
* `B`, `B'`, `hB`, `hB'`: a number of bits below each of the two claimed errors

The result is the two hierarchies, with policies that follow the soft rule, and a situation with `n`
moves left. -/
theorem copies_grow (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : m.η < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (n : ℕ) {B B' : ℝ}
    (hB : B < (2 * m.β / m.η - 1) ^ n * ε₀)
    (hB' : B' < (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) * ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀) :
    ∃ N N' : OpenHier Unit Unit ℕ Unit PlaceSt, N.par = m ∧ Near N N' 0 ε₀ ∧ N.Ok ∧ N'.Ok ∧
      N.Sound ∧ N'.Sound ∧ (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) ∧
        (∀ i x a, ∀ y ∈ ((N.base.model i).moveLawOf x a).support, y.1 = 1) ∧
        ∃ p p', N.Consistent p ∧ N'.Consistent p' ∧
          ∃ s, N.base.rank s = n ∧ B < N'.L p' s - N.L p s ∧ B' < N.P p s - N'.P p' s := by
  have hc : ∀ σ : Bool, 0 ≤ cond σ 0 ε₀ := fun σ => by cases σ <;> simp [h0]
  have hc' : ∀ σ : Bool, 0 ≤ cond σ ε₀ 0 := fun σ => by cases σ <;> simp [h0]
  have hu : ∀ σ : Bool, cond σ ε₀ 0 - cond σ 0 ε₀ = cond σ ε₀ (-ε₀) := fun σ => by
    cases σ <;> simp
  have hn : (n : ℝ) * (1 + m.η) < n * (1 + m.η) + 1 := lt_add_one _
  have hn0 : 0 ≤ (n : ℝ) * (1 + m.η) + 1 := by positivity
  obtain ⟨p, hp⟩ := copyAt_policy (m := m) (n * (1 + m.η) + 1) (fun σ => cond σ ε₀ 0)
    (fun σ => cond σ 0 ε₀)
  obtain ⟨p', hp'⟩ := copyAt_policy (m := m) (n * (1 + m.η) + 1) (fun σ => cond σ 0 ε₀)
    (fun σ => cond σ ε₀ 0)
  obtain ⟨h1, h2⟩ := copy_apart hζ hξ hη hβ hp₀ hω hn hc' hc hp hp' true
  rw [mixBits_sub hu] at h1
  rw [lotBits_sub hη hβ hu hu] at h2
  obtain ⟨j, hj1, hj2⟩ := ((h1.eventually (lt_mem_nhds hB)).and
    (h2.eventually (lt_mem_nhds hB'))).exists
  obtain ⟨k1, k2, k3, k4⟩ := copy_pair (m := m) hζ hη hβ hp₀ hω hn0 h0 j
  have k5 : (copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀) j).base.rank
      (sit ⟨n, true, 0⟩) = n := copying_rank _
  exact ⟨_, _, rfl, k1, copying_ok, copying_ok, k2, k3, k4, copying_time, p j, p' j, hp j, hp' j, _,
    k5, hj1, hj2⟩

/-- **The least bounds if all moves of a situation take equally long.** Two lists of numbers bound
the errors, whatever actions the robot has, if and only if they are nowhere below `g^n ε₀` for the
long-term level and `evenPower m ε₀ n` for the power, with `g = evenPace m`. This holds for all
positive numbers of the metric.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: these numbers of the metric are positive
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `E`, `F`: the bounds for the long-term level and for the power

The result is the equivalence. -/
theorem evenBounds_iff {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) {E F : ℕ → ℝ} :
    (∀ Ar : Type, EvenBounds Ar m ε₀ E F) ↔
      ∀ n, evenPace m ^ n * ε₀ ≤ E n ∧ evenPower m ε₀ n ≤ F n := by
  constructor
  · intro hE
    rcases le_total m.β (m.η * (1 + m.β)) with h | h
    · intro n
      rw [evenPace_eq hη h, evenPower_eq hη hβ h]
      exact (evenBounds_two hζ hξ hη hβ hp₀ hω h h0).1 (hE Bool) n
    · intro n
      have h1 : evenPace m = 2 * m.β / m.η - 1 := by
        refine max_eq_right ?_
        rw [le_sub_iff_add_le, le_div_iff₀ hη]
        linarith
      have h2 : m.η < m.β := (lt_mul_of_one_lt_right hη (lt_add_of_pos_right 1 hβ)).trans_le h
      have key : ∀ B B', B < evenPace m ^ n * ε₀ → B' < evenPower m ε₀ n → B < E n ∧ B' < F n :=
        fun B B' hB hB' => by
          rw [h1] at hB
          rw [evenPower, h1] at hB'
          obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, k0, p, p', k8, k9, s, k10, k11, k12⟩ :=
            copies_grow hζ hξ hη h2 hp₀ hω h0 n hB hB'
          have h3 := hE ℕ N N' k1 (fun i x _ => ⟨1, fun a _ => k0 i x a⟩) k2 k3 k4 k5 k6 k7 p p'
            k8 k9 s
          rw [k10, abs_sub_comm] at h3
          exact ⟨(k11.trans_le (le_abs_self _)).trans_le h3.1,
            (k12.trans_le (le_abs_self _)).trans_le h3.2⟩
      exact ⟨le_of_forall_lt fun B hB => (key B _ hB (sub_one_lt _)).1,
        le_of_forall_lt fun B hB => (key _ B (sub_one_lt _) hB).2⟩
  · intro hE Ar N N' h1 hN h2 h3 h4 h5 h6 h7 p p' h8 h9 s
    obtain ⟨h10, h11⟩ := evenBounds_of hξ hη hβ.le h0 Ar N N' h1 hN h2 h3 h4 h5 h6 h7 p p' h8 h9 s
    exact ⟨h10.trans (hE _).1, h11.trans (hE _).2⟩

end SafeAgents.Rough
