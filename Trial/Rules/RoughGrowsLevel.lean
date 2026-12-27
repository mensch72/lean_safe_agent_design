import Trial.Rules.RoughGrowsFactor
import SafeAgents.Power.WholeLowCore

/-!
# For a small exponent of the long-term level, errors can grow faster

`near_rule_sharp` in `RoughSharp.lean` bounds how much power and long-term level change if the
values at the edge of a hierarchy are wrong by at most `ε₀` bits and the robot follows the soft rule
in both hierarchies: by the factor `1 + 2β max(1, 1/η)` for each move. `RoughGrowsFactor.lean` shows
that the factor `1 + 2β` cannot be avoided. For `η < 1` this leaves a gap. This file closes it from
below.

* `errors_grow`: for all numbers of the metric and for each number `n` of moves there are two
  hierarchies like this in which the long-term level differs by as much as one likes below `(1 +
  2β/η)^n ε₀` bits and the power by as much as one likes below `(1 + η ((1 + 2β/η)^n − 1)) ε₀` bits.

`RoughGrowsLeast.lean` has the matching bounds from above.

## The example

One person, one model and the places of `RoughGrowsWorld.lean`: a place is the number of moves left,
one of two sides, and how often the robot has turned away. The robot has two actions, help and turn
away.

* If the robot helps, the person can go to the next place on the same side, and this takes the time
  1. They do so only with the small chance `z = 2^(−j)`. Else they arrive on the other side, after a
  very long time `T` (`leapLaw`).
* If the robot turns away, the person cannot go there, and the next place on the same side is
  reached after the long time `T`.

At the end the power is `j²/η + d σ` and the long-term level `c σ + r j/β`. Here `σ` is the side,
`r` says how often the robot has turned away, and `j` is a large number (`leapAt`). So the robot
helps with a chance of about `2^(−j)` only.

## Why the errors grow

The robot's rule takes the mean of the long-term count over the next situations and leaves out how
long the move takes. For the robot, help is therefore a move to the other side, since this is what
happens with the chance `1 − z`. In the long-term count itself late outcomes hardly weigh, since `T`
is so long. There help is a move to the same side.

Let the levels after the move have the errors `a` on one side and `−a` on the other one. Then the
chance of help has the error `−β · 2a` in bits, and the level before the move the error `a + (β/η) ·
2a = (1 + 2β/η) a`. The power before the move has the error of the power after it, plus `−β · 2a`.

These statements hold in the limit of large `j`. `leap_tends` has the limits, `lowBits` and
`powBits` are the limits in bits, `lowBits_sub` and `powBits_sub` their errors.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained OpenHier Filter Topology

/-- The place that is reached late after help: one move less is left, and the side is the other one.

* `x`: the place before the move

The result is a place. -/
def Place.other (x : Place) : Place := ⟨x.left - 1, !x.side, x.away⟩

/-- The place after the robot has turned away: one move less is left, the side is the same, and one
more turning away is counted.

* `x`: the place before the move

The result is a place. -/
def Place.later (x : Place) : Place := ⟨x.left - 1, x.side, x.away + 1⟩

/-- The law of a move: time and next place. If the robot helps (`true`), the person goes to the next
place on the same side with the chance `z`, which takes the time 1, and else the place on the other
side is reached after the time `T`. If the robot turns away (`false`), the move takes the time `T`
and stays on its side.

* `z`: the chance that the person goes to the next place if the robot helps
* `T`: the time of all other moves
* `x`: the place before the move
* `a`: what the robot does

The result is a law on times and places. -/
noncomputable def leapLaw (z T : ℝ) (x : Place) (a : Bool) : Meas ℝ (ℝ × Place) :=
  if a then z • Meas.pure ((1 : ℝ), x.next true) + (1 - z) • Meas.pure (T, x.other)
  else Meas.pure (T, x.later)

/-- **One person and one model with these moves.** The person has one waypoint, the next place on
the same side. They can reach it for sure if the robot helps and not at all if it turns away. What
they probably do is another matter: this is what `leapLaw` says.

* `m`: the numbers of the metric
* `z`: the chance that the person goes to the next place if the robot helps
* `T`: the time of all other moves
* `f`: the power at the end, in bits, for each place
* `e`: the long-term level at the end, in bits, for each place

The result is a hierarchy with values at its edge. -/
noncomputable def leaping (m : MetricPar) (z T : ℝ) (f e : Place → ℝ) :
    OpenHier Unit Unit Bool Unit PlaceSt where
  base :=
    { (branching m e).base with
      model := fun _ =>
        { (branching m e).base.model () with moveLawOf := leapLaw z T } }
  aimOf := (branching m e).aimOf
  par := m
  edgeV := (branching m f).edgeV
  edgeVL := (branching m e).edgeVL

variable {m : MetricPar} {z T ε₀ : ℝ} {f f' e e' : Place → ℝ} {p : Sit Unit PlaceSt → Bool → ℝ}

/-- With each move the number of moves left goes down by one.

* `z`, `T`: the two numbers of the law
* `x`, `a`: the place before the move and what the robot does
* `y`, `h`: time and place after the move; they can occur

The result is the equation. -/
theorem leapLaw_left {x : Place} {a : Bool} {y : ℝ × Place} (h : y ∈ (leapLaw z T x a).support) :
    y.2.left = x.left - 1 := by
  classical
  cases a with
  | true =>
    rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul h))
      rfl
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul h))
      rfl
  | false =>
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
    rfl

/-- No move takes a negative time.

* `z`, `T`, `hT`: the two numbers of the law; the time is not negative
* `x`, `a`: the place before the move and what the robot does
* `y`, `h`: time and place after the move; they can occur

The result is the inequality. -/
theorem leapLaw_dur (hT : 0 ≤ T) {x : Place} {a : Bool} {y : ℝ × Place}
    (h : y ∈ (leapLaw z T x a).support) : 0 ≤ y.1 := by
  classical
  cases a with
  | true =>
    rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul h))
      exact zero_le_one
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul h))
      exact hT
  | false =>
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
    exact hT

/-- The weights of the law are not negative and add up to 1.

* `z`, `T`, `h0`, `h1`: the two numbers of the law; the chance lies between 0 and 1
* `x`, `a`: the place before the move and what the robot does

The result is that proposition. -/
theorem leapLaw_isProb (h0 : 0 ≤ z) (h1 : z ≤ 1) (x : Place) (a : Bool) :
    (leapLaw z T x a).IsProb := by
  cases a with
  | true => exact WholeLow.isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨h0, h1⟩
  | false => exact Meas.isProb_pure _

/-- The hand-overs are those of the world in `RoughGrowsRule.lean`: there are none.

* `m`: the numbers of the metric (implicit)
* `z`, `T`: the chance that the person goes to the next place, and the time of all other moves
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `s`: the situation

The result is the equation. -/
theorem leaping_hand (s : Sit Unit PlaceSt) :
    (leaping m z T f e).base.hand s = (branching m e).base.hand s := rfl

/-- The robot moves in the same situations as in the world of `RoughGrowsRule.lean`: where at least
one move is left.

* `m`: the numbers of the metric (implicit)
* `z`, `T`: the chance that the person goes to the next place, and the time of all other moves
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `s`: the situation

The result is the equivalence. -/
theorem leaping_moves (s : Sit Unit PlaceSt) :
    (leaping m z T f e).Moves s ↔ (branching m e).Moves s := Iff.rfl

/-- The hierarchy ends: each move leads to a situation of lower rank, and the robot always has an
action.

* `m`: the numbers of the metric (implicit)
* `z`, `T`: the chance that the person goes to the next place, and the time of all other moves
* `f`, `e`: the power and the long-term level at the end, in bits, for each place

The result is `OpenHier.Ok`. -/
theorem leaping_ok : (leaping m z T f e).Ok where
  hand := (branching_ok (m := m) (e := e)).hand
  way := (branching_ok (m := m) (e := e)).way
  act i x up hh ht a ha y hy := by
    have hx : x.left ≠ 0 := by simpa [leaping, branching] using ht
    have h := leapLaw_left hy
    simp only [leaping, branching, h]
    omega
  menu := (branching_ok (m := m) (e := e)).menu

/-- The numbers of the hierarchy make sense: weights are not negative, chances add up to 1, and so
on.

* `m`: the numbers of the metric (implicit)
* `z`, `T`: the chance that the person goes to the next place, and the time of all other moves
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `hζ`, `hp`, `hω`: these numbers of the metric are positive
* `h0`, `h1`, `hT`: the chance lies between 0 and 1, and the time is not negative
* `hf`: the power at the end is nowhere negative

The result is `OpenHier.Sound`. -/
theorem leaping_sound (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ z) (h1 : z ≤ 1)
    (hT : 0 ≤ T) (hf : ∀ x, 0 ≤ f x) : (leaping m z T f e).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp.le
  zeta := hζ
  humans _ := zero_lt_one
  aim := (branching_sound (e := f) hζ hp hω hf).aim
  move _ x _ a _ := leapLaw_isProb h0 h1 x a
  dur _ _ _ _ _ _ hy := leapLaw_dur hT hy
  handed := (branching_sound (e := f) hζ hp hω hf).handed
  rate := hω
  one_le_edge := (branching_sound (e := f) hζ hp hω hf).one_le_edge
  edge_pos s := by
    match s with
    | [] => exact zero_lt_one
    | ix :: _ => exact Real.rpow_pos_of_pos two_pos _

/-- Two such hierarchies are close to each other if their values at the end are.

* `m`: the numbers of the metric (implicit)
* `z`, `T`: the two numbers of the law of moves, the same in both
* `ε₀`, `h0`: how much the values at the end differ, in bits; not negative
* `f`, `f'`, `hf`: the power at the end in the two hierarchies
* `e`, `e'`, `he`: the long-term level at the end in the two hierarchies
* `hζ`, `hη`: these numbers of the metric are not negative

The result is `Near`, with no difference in chances and times. -/
theorem leaping_near (hζ : 0 ≤ m.ζ) (hη : 0 ≤ m.η) (h0 : 0 ≤ ε₀) (hf : ∀ x, |f x - f' x| ≤ ε₀)
    (he : ∀ x, |e x - e' x| ≤ ε₀) : Near (leaping m z T f e) (leaping m z T f' e') 0 ε₀ := by
  have key : ∀ x : ℝ, Upto 0 x x := fun x => ⟨by simp, by simp⟩
  have h1 := branching_near (m := m) hζ hη h0 hf
  have h2 := branching_near (m := m) hζ hη h0 he
  exact ⟨rfl, rfl, fun s => Iff.rfl, h2.hand_law, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => key _, fun _ _ _ _ _ _ _ _ _ => key _,
    fun _ _ _ _ _ _ _ => key _, h1.edgeV, h2.edgeVL⟩

/-- The mean after help.

* `z`, `T`: the two numbers of the law
* `x`: the place before the move
* `w`: the numbers whose mean is taken

The result is the mean as a sum of two terms. -/
theorem expect_leapLaw_true (x : Place) (w : ℝ × Place → ℝ) :
    Meas.expect (leapLaw z T x true) w = z * w (1, x.next true) + (1 - z) * w (T, x.other) := by
  rw [leapLaw, ite_eq_left rfl, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]

/-- The mean after turning away.

* `z`, `T`: the two numbers of the law
* `x`: the place before the move
* `w`: the numbers whose mean is taken

The result is the only value that occurs. -/
theorem expect_leapLaw_false (x : Place) (w : ℝ × Place → ℝ) :
    Meas.expect (leapLaw z T x false) w = w (T, x.later) := Meas.expect_pure _ _

/-- What the person can reach, before a move: 1 plus the term of the only waypoint.

* `m`: the numbers of the metric (implicit)
* `z`, `T`: the chance that the person goes to the next place, and the time of all other moves
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`: the behaviour of the robot (implicit)
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem leaping_V {x : Place} (hx : x.left ≠ 0) : (leaping m z T f e).V p () (sit x) =
    1 + termReal m.ζ (1 / m.p₀) (p (sit x) true * expFactor m.ωH 1) *
      (leaping m z T f e).V p () (sit (x.next true)) := by
  rw [sit, V_move leaping_ok p () (sit_hand (m := m) (e := e) x) (by simp [leaping, branching, hx])]
  show 1 + ∑ y ∈ {((none : Option Unit), x.next true)}, _ = _
  rw [Finset.sum_singleton]
  show 1 + termReal m.ζ ((1 * 1) / m.p₀) (∑ a : Bool, p (sit x) a *
    Meas.expect ((branching m e).aimOf () () x (none, x.next true) a) (expFactor m.ωH)) * _ = _
  rw [Fintype.sum_bool, aim_true, aim_false, Meas.expect_pure, Meas.expect_zero, mul_zero, add_zero,
    one_mul]
  rfl

/-- The long-term count before a move. It has three parts: help with an early and with a late
arrival, and turning away.

* `m`: the numbers of the metric (implicit)
* `z`, `T`: the chance that the person goes to the next place, and the time of all other moves
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`: the behaviour of the robot (implicit)
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem leaping_VL {x : Place} (hx : x.left ≠ 0) : (leaping m z T f e).VL p (sit x) =
    p (sit x) true * (z * ((2 : ℝ) ^ (-(m.η * (leaping m z T f e).P p (sit x))) * stayExp m.ωr 1 +
        expFactor m.ωr 1 * (leaping m z T f e).VL p (sit (x.next true))) +
      (1 - z) * ((2 : ℝ) ^ (-(m.η * (leaping m z T f e).P p (sit x))) * stayExp m.ωr T +
        expFactor m.ωr T * (leaping m z T f e).VL p (sit x.other))) +
      p (sit x) false * ((2 : ℝ) ^ (-(m.η * (leaping m z T f e).P p (sit x))) * stayExp m.ωr T +
        expFactor m.ωr T * (leaping m z T f e).VL p (sit x.later)) := by
  rw [sit, VL_move leaping_ok p (sit_hand (m := m) (e := e) x)
    (by simp [leaping, branching, hx])]
  show ∑ a : Bool, p (sit x) a * Meas.expect (leapLaw z T x a) _ = _
  rw [Fintype.sum_bool, expect_leapLaw_true, expect_leapLaw_false]
  rfl

/-- The robot's chances by the soft rule: in proportion to the power `−β/η` of the mean long-term
count after the move.

* `m`: the numbers of the metric (implicit)
* `z`, `T`: the chance that the person goes to the next place, and the time of all other moves
* `f`, `e`: the power and the long-term level at the end, in bits, for each place
* `p`, `hc`: the behaviour of the robot; it is consistent
* `hN`: the numbers of the hierarchy make sense
* `hz`, `hz1`: the chance that the person goes is above 0 and at most 1
* `x`, `hx`: a place with at least one move left
* `a`, `ha`: the mean long-term count after help
* `b`, `hb`: the long-term count after turning away

The result has the chance of help and the chance of turning away. -/
theorem leaping_chance (hN : (leaping m z T f e).Sound) (hz : 0 < z) (hz1 : z ≤ 1)
    (hc : (leaping m z T f e).Consistent p) {x : Place}
    (hx : x.left ≠ 0) {a b : ℝ}
    (ha : a = z * (leaping m z T f e).VL p (sit (x.next true)) +
      (1 - z) * (leaping m z T f e).VL p (sit x.other))
    (hb : b = (leaping m z T f e).VL p (sit x.later)) :
    p (sit x) true = a ^ (-(m.β / m.η)) / (a ^ (-(m.β / m.η)) + b ^ (-(m.β / m.η))) ∧
      p (sit x) false = 1 - p (sit x) true := by
  have hp := consistent_laws leaping_ok hc
  have l0 : ∀ s, 0 < (leaping m z T f e).VL p s := fun s => VL_pos leaping_ok hN hp s
  have a0 : 0 < a := ha ▸ add_pos_of_pos_of_nonneg (mul_pos hz (l0 _))
    (mul_nonneg (sub_nonneg.2 hz1) (l0 _).le)
  have b0 : 0 < b := hb ▸ l0 _
  have key : ∀ c : ℝ, 0 < c → (2 : ℝ) ^ (m.β * levelL m.η c) = c ^ (-(m.β / m.η)) := fun c hc => by
    rw [levelL, show m.β * (-(1 / m.η) * Real.logb 2 c) = Real.logb 2 c * (-(m.β / m.η)) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hc]
  have q1 : (leaping m z T f e).Q p (sit x) true = levelL m.η a := by
    rw [sit, Q_eq leaping_ok]
    show levelL m.η (Meas.expect (leapLaw z T x true) _) = _
    rw [expect_leapLaw_true, ha]
    rfl
  have q2 : (leaping m z T f e).Q p (sit x) false = levelL m.η b := by
    rw [sit, Q_eq leaping_ok]
    show levelL m.η (Meas.expect (leapLaw z T x false) _) = _
    rw [expect_leapLaw_false, hb]
    rfl
  have h1 : ∀ c, p (sit x) c = softRule (Finset.univ : Finset Bool) m.β
      (fun c => (leaping m z T f e).Q p (sit x) c) c := fun c =>
    hc (sit x) (sit_moves (m := m) (e := e) hx) c
  have h4 := h1 true
  have h5 := h1 false
  simp only [softRule, Finset.mem_univ, ite_true, Fintype.sum_bool, q1, q2, key a a0,
    key b b0] at h4 h5
  have a1 := Real.rpow_pos_of_pos a0 (-(m.β / m.η))
  have a2 := Real.rpow_pos_of_pos b0 (-(m.β / m.η))
  refine ⟨h4, ?_⟩
  rw [h4, h5]
  field_simp
  ring

/-- **The chance of help, in units of `z`, has a limit** if the mean counts after the two actions
have limits, in suitable units.

* `t`: the exponent of the rule, `β/η` (implicit)
* `z`, `hz`: the chance that the person goes; it tends to 0
* `g`, `a`, `hg`, `ha`: the mean count after help; it tends to the positive number `a`
* `h`, `b`, `hh`, `hb`: the count after turning away; it tends to the positive number `b`

The result is the limit `(b / a)^t`. -/
theorem lot_tends {t : ℝ} {z g h : ℕ → ℝ} {a b : ℝ} (hz : Tendsto z atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 a)) (hh : Tendsto h atTop (𝓝 b)) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun j => g j ^ (-t) / (z j * g j ^ (-t) + h j ^ (-t))) atTop (𝓝 ((b / a) ^ t)) := by
  have h1 := hg.rpow_const (p := -t) (Or.inl ha.ne')
  have h2 := hh.rpow_const (p := -t) (Or.inl hb.ne')
  have h3 := h1.div ((hz.mul h1).add h2) (by
    rw [zero_mul, zero_add]
    exact (Real.rpow_pos_of_pos hb _).ne')
  rwa [zero_mul, zero_add, Real.rpow_neg ha.le, Real.rpow_neg hb.le, inv_div_inv,
    ← Real.div_rpow hb.le ha.le] at h3

/-- `2^(−c j²)` goes to 0 so fast that a factor `2^(c a j)` does not matter.

* `c`, `hc`: a positive number
* `a`: any number

The result is the limit 0. -/
theorem square_tends {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(c * ((j : ℝ) ^ 2 - a * j)))) atTop (𝓝 0) := by
  refine small_tends hc ?_
  have h1 : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun j : ℕ => (j : ℝ) + (-a)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ h1
  exact (h1.atTop_mul_atTop₀ h2).congr fun j => by ring

/-- **The world number `j`**: the person goes on with the chance `2^(−j)`, long moves have the
discount `2^(−3j)`, and at the end the power is `j²/η + d σ` and the long-term level `c σ + r j/β`,
where `σ` is the side and `r` says how often the robot has turned away.

* `m`: the numbers of the metric
* `d`: the part of the power at the end that depends on the side
* `c`: the part of the long-term level at the end that depends on the side
* `j`: the number of the world

The result is a hierarchy with values at its edge. -/
noncomputable def leapAt (m : MetricPar) (d c : Bool → ℝ) (j : ℕ) :
    OpenHier Unit Unit Bool Unit PlaceSt :=
  leaping m ((2 : ℝ) ^ (-(j : ℝ))) (3 * j * Real.log 2 / m.ωr)
    (fun x => (j : ℝ) ^ 2 / m.η + d x.side) (fun x => c x.side + x.away * (j / m.β))

/-- The limit of the long-term level in bits, without the terms that grow with `j`: at the end `c`,
and before a move the level after it on the same side, plus `β/η` times the difference to the other
side, plus what the discount for the time 1 adds. The last two arguments are the number of moves
left and the side.

* `m`: the numbers of the metric
* `c`: the part of the long-term level at the end that depends on the side

The result is a number for each number of moves and each side. -/
noncomputable def lowBits (m : MetricPar) (c : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, σ => c σ
  | k + 1, σ => lowBits m c k σ + m.β / m.η * (lowBits m c k σ - lowBits m c k (!σ)) -
      1 / m.η * Real.logb 2 (expFactor m.ωr 1)

/-- The limit of the power in bits, without the terms that grow with `j`: at the end `d`, and before
a move the power after it, minus `β` times the difference of the long-term levels on the two sides,
plus a constant. The last two arguments are the number of moves left and the side.

* `m`: the numbers of the metric
* `d`: the part of the power at the end that depends on the side
* `c`: the part of the long-term level at the end that depends on the side

The result is a number for each number of moves and each side. -/
noncomputable def powBits (m : MetricPar) (d c : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, σ => d σ
  | k + 1, σ => powBits m d c k σ - m.β * (lowBits m c k σ - lowBits m c k (!σ)) + pathBits m

/-- The numbers of these hierarchies make sense.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `d`, `c`, `hd`: the parts of power and long-term level at the end that depend on the side; the
  first is not negative
* `j`: the number of the world

The result is `OpenHier.Sound`. -/
theorem leapAt_sound (hζ : 0 < m.ζ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    {d c : Bool → ℝ} (hd : ∀ σ, 0 ≤ d σ) (j : ℕ) : (leapAt m d c j).Sound := by
  refine leaping_sound hζ hp₀ hω (Real.rpow_pos_of_pos two_pos _).le ?_ ?_ fun x => ?_
  · exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg j))
  · have := Real.log_pos one_lt_two
    positivity
  · have := hd x.side
    positivity

/-- The discount of a long move is `2^(−3j)`.

* `m`: the numbers of the metric (implicit)
* `hω`: the rate of the discount is positive
* `j`: the number of the world

The result is the equation. -/
theorem expFactor_long (hω : 0 < m.ωr) (j : ℕ) :
    expFactor m.ωr (3 * j * Real.log 2 / m.ωr) = (2 : ℝ) ^ (-(3 * (j : ℝ))) := by
  rw [expFactor, mul_div_cancel₀ _ hω.ne', Real.rpow_def_of_pos two_pos]
  ring_nf

/-- The weight of a stay is at most `1/ω_r`, however long it is.

* `m`: the numbers of the metric (implicit)
* `hω`: the rate of the discount is positive
* `D`: the time of the stay

The result is the inequality. -/
theorem stayExp_le (hω : 0 < m.ωr) (D : ℝ) : stayExp m.ωr D ≤ 1 / m.ωr :=
  div_le_div_of_nonneg_right (by have : 0 < expFactor m.ωr D := Real.exp_pos _
                                 linarith) hω.le

/-- The chance of an action by the rule, written in units that suit the limit: `N` for the count
after help and `N · I` for the count after turning away.

* `t`: the exponent of the rule (implicit)
* `a`, `g`, `ha`, `hg`: the count after help and the same in its unit
* `b`, `h`, `hb`, `hh`: the count after turning away and the same in its unit
* `N`, `I`, `hN`, `hI`: the units; they are positive
* `Z`, `hZ`: the power `t` of `I`

The result is the equation. -/
theorem lot_scale {t a b g h N I Z : ℝ} (hg : 0 < g) (hh : 0 < h) (hN : 0 < N) (hI : 0 < I)
    (hZ : I ^ t = Z) (ha : a = g / N) (hb : b = h / (N * I)) :
    a ^ (-t) / (a ^ (-t) + b ^ (-t)) * Z = g ^ (-t) / (Z⁻¹ * g ^ (-t) + h ^ (-t)) := by
  have z0 : 0 < Z := hZ ▸ Real.rpow_pos_of_pos hI _
  have e1 : a ^ (-t) = g ^ (-t) * N ^ t := by
    rw [ha, Real.div_rpow hg.le hN.le, Real.rpow_neg hN.le, div_inv_eq_mul]
  have e2 : b ^ (-t) = h ^ (-t) * (N ^ t * Z) := by
    rw [hb, Real.div_rpow hh.le (mul_pos hN hI).le, Real.rpow_neg (mul_pos hN hI).le,
      div_inv_eq_mul, Real.mul_rpow hN.le hI.le, hZ]
  have g1 := Real.rpow_pos_of_pos hg (-t)
  have h1 := Real.rpow_pos_of_pos hh (-t)
  have n1 := Real.rpow_pos_of_pos hN t
  rw [e1, e2]
  field_simp

/-- There is no hand-over in these worlds.

* `m`: the numbers of the metric (implicit)
* `d`, `c`: the part of the power and of the long-term level at the end that depends on the side
* `j`: the number of the world
* `x`: the place

The result is the equation. -/
theorem leapAt_hand (d c : Bool → ℝ) (j : ℕ) (x : Place) :
    (leapAt m d c j).base.hand (sit x) = none := sit_hand (m := m) (e := fun _ => 0) x

/-- **The limits**: with `n` moves left and in units that depend on `j`, the count of the person
tends to `2^(ζ powBits)` and the long-term count to `2^(−η lowBits)`. The proof goes by induction
over the moves. In the long-term count the part with the present power vanishes in the limit,
because `j²` grows faster than each multiple of `j`. The late arrivals vanish, because their
discount is `2^(−3j)`. What remains is help with an early arrival.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: these numbers of the metric are positive
* `d`, `c`, `hd`: the parts of power and long-term level at the end that depend on the side; the
  first is not negative
* `p`, `hp`: for each world the behaviour of the robot; it is consistent
* `n`, `σ`, `k`: the place: the moves left, the side, and how often the robot has turned away

The result has the two limits. -/
theorem leap_tends (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {d c : Bool → ℝ} (hd : ∀ σ, 0 ≤ d σ) {p : ℕ → Sit Unit PlaceSt → Bool → ℝ}
    (hp : ∀ j, (leapAt m d c j).Consistent (p j)) : ∀ n σ k,
    Tendsto (fun j : ℕ => (leapAt m d c j).V (p j) () (sit ⟨n, σ, k⟩) *
        (2 : ℝ) ^ (-(m.ζ * ((j : ℝ) ^ 2 / m.η - n * j)))) atTop
          (𝓝 ((2 : ℝ) ^ (m.ζ * powBits m d c n σ))) ∧
      Tendsto (fun j : ℕ => (leapAt m d c j).VL (p j) (sit ⟨n, σ, k⟩) *
        (2 : ℝ) ^ (k * (j / (m.β / m.η)) + 2 * n * j)) atTop
          (𝓝 ((2 : ℝ) ^ (-(m.η * lowBits m c n σ))))
  | 0, σ, k => by
    have h1 : ∀ j : ℕ, (leapAt m d c j).V (p j) () (sit ⟨0, σ, k⟩) *
        (2 : ℝ) ^ (-(m.ζ * ((j : ℝ) ^ 2 / m.η - (0 : ℕ) * j))) = 2 ^ (m.ζ * d σ) := fun j => by
      rw [V_edge (p j) () (leapAt_hand d c j ⟨0, σ, k⟩)
        (by simp [atEdge, leapAt, leaping, branching, sit])]
      show (2 : ℝ) ^ (m.ζ * ((j : ℝ) ^ 2 / m.η + d σ)) * _ = _
      rw [← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    have h2 : ∀ j : ℕ, (leapAt m d c j).VL (p j) (sit ⟨0, σ, k⟩) *
        (2 : ℝ) ^ (k * (j / (m.β / m.η)) + 2 * (0 : ℕ) * j) = 2 ^ (-(m.η * c σ)) := fun j => by
      rw [VL_edge (p j) (leapAt_hand d c j ⟨0, σ, k⟩)
        (by simp [atEdge, leapAt, leaping, branching, sit])]
      show (2 : ℝ) ^ (-(m.η * (c σ + k * (j / m.β)))) * _ = _
      rw [← Real.rpow_add two_pos]
      congr 1
      push_cast
      field_simp
      ring
    simp only [h1, h2, powBits, lowBits]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | n + 1, σ, k => by
    obtain ⟨hv, hx⟩ := leap_tends hζ hξ hη hβ hp₀ hω hd hp n σ k
    obtain ⟨-, hy⟩ := leap_tends hζ hξ hη hβ hp₀ hω hd hp n (!σ) k
    obtain ⟨-, hw⟩ := leap_tends hζ hξ hη hβ hp₀ hω hd hp n σ (k + 1)
    have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
    have t0 : 0 < m.β / m.η := div_pos hβ hη
    have hS := fun j => leapAt_sound (m := m) (c := c) hζ hη hp₀ hω hd j
    have hL := fun j => consistent_laws (leaping_ok : (leapAt m d c j).Ok) (hp j)
    have l0 : ∀ j s, 0 < (leapAt m d c j).VL (p j) s := fun j s => VL_pos leaping_ok (hS j) (hL j) s
    have hne : (⟨n + 1, σ, k⟩ : Place).left ≠ 0 := Nat.succ_ne_zero n
    set V0 : ℕ → ℝ := fun j => (leapAt m d c j).V (p j) () (sit ⟨n, σ, k⟩) with eV0
    set X : ℕ → ℝ := fun j => (leapAt m d c j).VL (p j) (sit ⟨n, σ, k⟩) with eX
    set Y : ℕ → ℝ := fun j => (leapAt m d c j).VL (p j) (sit ⟨n, !σ, k⟩) with eY
    set W : ℕ → ℝ := fun j => (leapAt m d c j).VL (p j) (sit ⟨n, σ, k + 1⟩) with eW
    set q : ℕ → ℝ := fun j => p j (sit ⟨n + 1, σ, k⟩) true with eq
    set z : ℕ → ℝ := fun j => (2 : ℝ) ^ (-(j : ℝ)) with ez
    set N : ℕ → ℝ := fun j => (2 : ℝ) ^ (k * (j / (m.β / m.η)) + 2 * n * j) with eN
    set I : ℕ → ℝ := fun j => (2 : ℝ) ^ ((j : ℝ) / (m.β / m.η)) with eI
    set Z : ℕ → ℝ := fun j => (2 : ℝ) ^ (j : ℝ) with eZ
    set x := (2 : ℝ) ^ (-(m.η * lowBits m c n σ)) with ex
    set y := (2 : ℝ) ^ (-(m.η * lowBits m c n (!σ))) with ey
    have z0 : ∀ j, 0 < z j := fun j => u0 _
    have z1 : ∀ j, z j ≤ 1 := fun j =>
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg j))
    have zZ : ∀ j, z j = (Z j)⁻¹ := fun j => Real.rpow_neg two_pos.le _
    have hz : Tendsto z atTop (𝓝 0) := by
      have h := small_tends (c := 1) one_pos (tendsto_natCast_atTop_atTop (R := ℝ))
      exact h.congr fun j => by rw [one_mul]
    have hW : Tendsto (fun j => W j * (N j * I j)) atTop (𝓝 x) := by
      refine hw.congr fun j => ?_
      rw [eN, eI, ← Real.rpow_add two_pos]
      congr 2
      push_cast
      ring
    have hIZ : ∀ j, I j ^ (m.β / m.η) = Z j := fun j => by
      rw [eI, ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ t0.ne']
    have hG : Tendsto (fun j => z j * (X j * N j) + (1 - z j) * (Y j * N j)) atTop (𝓝 y) := by
      have h := (hz.mul hx).add ((hz.const_sub 1).mul hy)
      rwa [zero_mul, zero_add, sub_zero, one_mul] at h
    have hR := lot_tends (t := m.β / m.η) hz hG hW (u0 _) (u0 _)
    have hc : ∀ j, q j * Z j = (z j * (X j * N j) + (1 - z j) * (Y j * N j)) ^ (-(m.β / m.η)) /
        (z j * (z j * (X j * N j) + (1 - z j) * (Y j * N j)) ^ (-(m.β / m.η)) +
          (W j * (N j * I j)) ^ (-(m.β / m.η))) := fun j => by
      have h1 := (leaping_chance (hS j) (z0 j) (z1 j) (hp j) hne rfl rfl).1
      have h2 : 0 < z j * (X j * N j) + (1 - z j) * (Y j * N j) :=
        add_pos_of_pos_of_nonneg (mul_pos (z0 j) (mul_pos (l0 _ _) (u0 _)))
          (mul_nonneg (sub_nonneg.2 (z1 j)) (mul_pos (l0 _ _) (u0 _)).le)
      have h3 := lot_scale (t := m.β / m.η) (a := z j * X j + (1 - z j) * Y j) (b := W j) h2
        (mul_pos (l0 j _) (mul_pos (u0 _) (u0 _))) (u0 (k * (j / (m.β / m.η)) + 2 * n * j))
          (u0 ((j : ℝ) / (m.β / m.η))) (hIZ j)
          (by rw [eq_div_iff (u0 _).ne']; ring)
          (by rw [mul_div_assoc, div_self (mul_pos (u0 _) (u0 _)).ne', mul_one])
      rw [zZ j] at h3 ⊢
      rw [← h3, ← zZ j]
      exact congrArg (· * Z j) h1
    have hr : Tendsto (fun j => q j * Z j) atTop (𝓝 ((x / y) ^ (m.β / m.η))) :=
      hR.congr fun j => (hc j).symm
    have q0 : ∀ j, 0 < q j := fun j => by
      have h2 : 0 < z j * (X j * N j) + (1 - z j) * (Y j * N j) :=
        add_pos_of_pos_of_nonneg (mul_pos (z0 j) (mul_pos (l0 _ _) (u0 _)))
          (mul_nonneg (sub_nonneg.2 (z1 j)) (mul_pos (l0 _ _) (u0 _)).le)
      have h3 := Real.rpow_pos_of_pos h2 (-(m.β / m.η))
      have h4 := Real.rpow_pos_of_pos (mul_pos (l0 j (sit ⟨n, σ, k + 1⟩))
        (mul_pos (u0 (k * (j / (m.β / m.η)) + 2 * n * j)) (u0 ((j : ℝ) / (m.β / m.η)))))
          (-(m.β / m.η))
      refine (mul_pos_iff_of_pos_right (u0 (j : ℝ))).1 ?_
      rw [show q j * (2 : ℝ) ^ (j : ℝ) = _ from hc j]
      exact div_pos h3 (add_pos (mul_pos (z0 j) h3) h4)
    have hr' : (x / y) ^ (m.β / m.η) =
        2 ^ (-(m.β * (lowBits m c n σ - lowBits m c n (!σ)))) := by
      rw [ex, ey, ← Real.rpow_sub two_pos, ← Real.rpow_mul two_pos.le]
      congr 1
      field_simp
      ring
    have hE : 0 < pathFactor m := mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _)
      (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    have hV : Tendsto (fun j : ℕ => (leapAt m d c j).V (p j) () (sit ⟨n + 1, σ, k⟩) *
        (2 : ℝ) ^ (-(m.ζ * ((j : ℝ) ^ 2 / m.η - (n + 1 : ℕ) * j)))) atTop
          (𝓝 ((2 : ℝ) ^ (m.ζ * powBits m d c (n + 1) σ))) := by
      have h1 := square_tends (div_pos hζ hη) (m.η * (n + 1))
      have h2 := ((hr.rpow_const (p := m.ζ) (Or.inr hζ.le)).mul hv).const_mul (pathFactor m)
      have h3 := h1.add h2
      have e1 : 0 + pathFactor m * (((x / y) ^ (m.β / m.η)) ^ m.ζ *
          2 ^ (m.ζ * powBits m d c n σ)) = 2 ^ (m.ζ * powBits m d c (n + 1) σ) := by
        rw [zero_add, hr', ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, powBits, pathBits]
        rw [show m.ζ * (powBits m d c n σ - m.β * (lowBits m c n σ - lowBits m c n (!σ)) +
          1 / m.ζ * Real.logb 2 (pathFactor m)) = Real.logb 2 (pathFactor m) +
            (-(m.β * (lowBits m c n σ - lowBits m c n (!σ))) * m.ζ + m.ζ * powBits m d c n σ) by
              field_simp
              ring, Real.rpow_add two_pos (Real.logb 2 (pathFactor m)),
              Real.rpow_logb two_pos (by norm_num) hE]
      rw [e1] at h3
      refine h3.congr fun j => ?_
      have h4 : (leapAt m d c j).V (p j) () (sit ⟨n + 1, σ, k⟩) =
          1 + termReal m.ζ (1 / m.p₀) (q j * expFactor m.ωH 1) * V0 j := leaping_V hne
      rw [h4, termReal, Real.mul_rpow (y := expFactor m.ωH 1) (q0 j).le (Real.exp_pos _).le,
        Real.mul_rpow (q0 j).le (u0 _).le, pathFactor]
      have h5 : (2 : ℝ) ^ (-(m.ζ * ((j : ℝ) ^ 2 / m.η - (n + 1 : ℕ) * j))) =
          (2 : ℝ) ^ (-(m.ζ * ((j : ℝ) ^ 2 / m.η - n * j))) * Z j ^ m.ζ := by
        rw [eZ, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1
        push_cast
        ring
      have h6 : (2 : ℝ) ^ (-(m.ζ / m.η * ((j : ℝ) ^ 2 - m.η * (n + 1) * j))) =
          (2 : ℝ) ^ (-(m.ζ * ((j : ℝ) ^ 2 / m.η - (n + 1 : ℕ) * j))) := by
        congr 1
        push_cast
        field_simp
      rw [h6, add_mul, one_mul, add_right_inj]
      rw [h5]
      ring
    refine ⟨hV, ?_⟩
    set V1 : ℕ → ℝ := fun j => (leapAt m d c j).V (p j) () (sit ⟨n + 1, σ, k⟩) with eV1
    set U : ℕ → ℝ := fun j =>
      (2 : ℝ) ^ (-(m.η * (leapAt m d c j).P (p j) (sit ⟨n + 1, σ, k⟩))) with eU
    have v0 : ∀ j, 0 < V1 j := fun j =>
      zero_lt_one.trans_le (one_le_V leaping_ok (hS j) (hL j) () (sit ⟨n + 1, σ, k⟩))
    have hU : ∀ j, U j = V1 j ^ (-(m.η / m.ζ)) := fun j => by
      have h1 : (leapAt m d c j).P (p j) (sit ⟨n + 1, σ, k⟩) = levelI m.ζ (V1 j) := by
        show levelP m.ξ (fun _ : Unit => (1 : ℝ)) (fun _ => levelI m.ζ (V1 j)) = _
        rw [levelP, Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
        field_simp
      rw [eU]
      simp only [h1]
      rw [levelI, show -(m.η * (1 / m.ζ * Real.logb 2 (V1 j))) =
        Real.logb 2 (V1 j) * (-(m.η / m.ζ)) by ring, Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos (by norm_num) (v0 j)]
    have hu : Tendsto (fun j : ℕ => U j * (N j * Z j ^ 2)) atTop (𝓝 0) := by
      have h1 := hV.rpow_const (p := -(m.η / m.ζ)) (Or.inl (u0 _).ne')
      have h2 := h1.mul (square_tends one_pos
        (m.η * (n + 1) + k * (m.η / m.β) + 2 * n + 2))
      rw [mul_zero] at h2
      refine h2.congr fun j => ?_
      rw [Real.mul_rpow (v0 j).le (u0 _).le, hU j, mul_assoc]
      refine congrArg (V1 j ^ (-(m.η / m.ζ)) * ·) ?_
      rw [← Real.rpow_natCast (Z j) 2, eN, eZ, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      push_cast
      field_simp
      ring
    have hq : ∀ j, p j (sit ⟨n + 1, σ, k⟩) false = 1 - q j := fun j =>
      (leaping_chance (hS j) (z0 j) (z1 j) (hp j) hne rfl rfl).2
    have q1 : ∀ j, 0 ≤ 1 - q j := fun j => by
      rw [← hq j]
      exact (hL j (sit ⟨n + 1, σ, k⟩) (sit_moves (m := m) (e := fun _ => 0) hne)).1 _
    have hq0 : Tendsto q atTop (𝓝 0) := by
      have h := hr.mul hz
      rw [mul_zero] at h
      refine h.congr fun j => ?_
      rw [zZ j, mul_assoc, mul_inv_cancel₀ (u0 (j : ℝ)).ne', mul_one]
    have hI : Tendsto (fun j => (I j)⁻¹) atTop (𝓝 0) := by
      have h := small_tends (one_div_pos.2 t0) (tendsto_natCast_atTop_atTop (R := ℝ))
      refine h.congr fun j => ?_
      rw [eI, ← Real.rpow_neg two_pos.le]
      congr 2
      ring
    set S : ℕ → ℝ := fun j => q j * (z j * stayExp m.ωr 1 +
      (1 - z j) * stayExp m.ωr (3 * j * Real.log 2 / m.ωr)) +
        (1 - q j) * stayExp m.ωr (3 * j * Real.log 2 / m.ωr) with eS
    have s0 : ∀ j, 0 ≤ S j := fun j => by
      have h1 := stayExp_nonneg hω zero_le_one
      have h2 : 0 ≤ stayExp m.ωr (3 * j * Real.log 2 / m.ωr) := stayExp_nonneg hω (by
        have := Real.log_pos one_lt_two
        positivity)
      have h3 := sub_nonneg.2 (z1 j)
      exact add_nonneg (mul_nonneg (q0 j).le (add_nonneg (mul_nonneg (z0 j).le h1)
        (mul_nonneg h3 h2))) (mul_nonneg (q1 j) h2)
    have s1 : ∀ j, S j ≤ 1 / m.ωr := fun j => by
      have h1 := stayExp_le hω 1
      have h2 := stayExp_le hω (3 * j * Real.log 2 / m.ωr)
      have h3 := mul_le_mul_of_nonneg_left h1 (z0 j).le
      have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (z1 j))
      have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (q0 j).le
      have h6 := mul_le_mul_of_nonneg_left h2 (q1 j)
      refine (add_le_add h5 h6).trans (le_of_eq ?_)
      ring
    have hus : Tendsto (fun j => U j * (N j * Z j ^ 2) * S j) atTop (𝓝 0) := by
      have h := hu.mul_const (1 / m.ωr)
      rw [zero_mul] at h
      have h0 : ∀ j, 0 ≤ U j * (N j * Z j ^ 2) := fun j =>
        mul_nonneg (u0 _).le (mul_nonneg (u0 _).le (sq_nonneg _))
      exact squeeze_zero (fun j => mul_nonneg (h0 j) (s0 j))
        (fun j => mul_le_mul_of_nonneg_left (s1 j) (h0 j)) h
    have hx' : Tendsto (fun j => X j * N j) atTop (𝓝 x) := hx
    have hy' : Tendsto (fun j => Y j * N j) atTop (𝓝 y) := hy
    have hmain := (hus.add (hr.mul ((hx'.const_mul (expFactor m.ωr 1)).add
      (((hz.const_sub 1).mul (hz.pow 2)).mul hy')))).add
        ((((hq0.const_sub 1).mul hz).mul hI).mul hW)
    have e1 : 0 + (x / y) ^ (m.β / m.η) * (expFactor m.ωr 1 * x + (1 - 0) * 0 ^ 2 * y) +
        (1 - 0) * 0 * 0 * x = 2 ^ (-(m.η * lowBits m c (n + 1) σ)) := by
      have h1 : 0 < expFactor m.ωr 1 := Real.exp_pos _
      rw [hr', lowBits, show -(m.η * (lowBits m c n σ + m.β / m.η *
        (lowBits m c n σ - lowBits m c n (!σ)) - 1 / m.η * Real.logb 2 (expFactor m.ωr 1))) =
          -(m.β * (lowBits m c n σ - lowBits m c n (!σ))) + (Real.logb 2 (expFactor m.ωr 1) +
            -(m.η * lowBits m c n σ)) by
              field_simp
              ring, Real.rpow_add two_pos, Real.rpow_add two_pos (Real.logb 2 _),
        Real.rpow_logb two_pos (by norm_num) h1]
      ring
    rw [e1] at hmain
    refine hmain.congr fun j => ?_
    have h4 : (leapAt m d c j).VL (p j) (sit ⟨n + 1, σ, k⟩) =
        q j * (z j * (U j * stayExp m.ωr 1 + expFactor m.ωr 1 * X j) +
          (1 - z j) * (U j * stayExp m.ωr (3 * j * Real.log 2 / m.ωr) +
            expFactor m.ωr (3 * j * Real.log 2 / m.ωr) * Y j)) +
        p j (sit ⟨n + 1, σ, k⟩) false * (U j * stayExp m.ωr (3 * j * Real.log 2 / m.ωr) +
          expFactor m.ωr (3 * j * Real.log 2 / m.ωr) * W j) := leaping_VL hne
    have h5 : (2 : ℝ) ^ (k * (j / (m.β / m.η)) + 2 * (n + 1 : ℕ) * j) = N j * Z j ^ 2 := by
      rw [← Real.rpow_natCast (Z j) 2, eN, eZ, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    have h6 : (2 : ℝ) ^ (-(3 * (j : ℝ))) = z j ^ 3 := by
      rw [← Real.rpow_natCast (z j) 3, ez, ← Real.rpow_mul two_pos.le]
      congr 1
      push_cast
      ring
    rw [h4, hq j, h5, expFactor_long hω, h6, zZ j, eS]
    have h7 : Z j ≠ 0 := (u0 _).ne'
    have h8 : I j ≠ 0 := (u0 _).ne'
    simp only [zZ j]
    field_simp
    ring

/-- **The error of the long-term level grows by the factor `1 + 2β/η` with every move.**

* `m`: the numbers of the metric (implicit)
* `c`, `c'`, `ε`, `h`: the levels at the end in two worlds; they differ by `ε` on the side `true`
  and by `−ε` on the other one
* `n`, `σ`: the number of moves left and the side

The result is the difference of the two limits. -/
theorem lowBits_sub {c c' : Bool → ℝ} {ε : ℝ} (h : ∀ σ, c' σ - c σ = cond σ ε (-ε)) :
    ∀ n σ, lowBits m c' n σ - lowBits m c n σ = (1 + 2 * (m.β / m.η)) ^ n * cond σ ε (-ε)
  | 0, σ => by simpa [lowBits] using h σ
  | n + 1, σ => by
    have h1 := lowBits_sub h n σ
    have h2 := lowBits_sub h n (!σ)
    have h3 : cond (!σ) ε (-ε) = -cond σ ε (-ε) := by cases σ <;> simp
    rw [h3] at h2
    simp only [lowBits, pow_succ]
    linear_combination (1 + m.β / m.η) * h1 - m.β / m.η * h2

/-- **The error of the power** adds `2β` times the error of the long-term level with every move.

* `m`: the numbers of the metric (implicit)
* `hη`: the exponent of the long-term level is not 0
* `d`, `d'`, `hd`: the powers at the end in two worlds; the first is `ε` higher on the side `true`
  and `ε` lower on the other one
* `c`, `c'`, `ε`, `h`: the levels at the end in two worlds; the second is `ε` higher on the side
  `true` and `ε` lower on the other one
* `n`, `σ`: the number of moves left and the side

The result is the difference of the two limits. -/
theorem powBits_sub (hη : m.η ≠ 0) {d d' c c' : Bool → ℝ} {ε : ℝ}
    (h : ∀ σ, c' σ - c σ = cond σ ε (-ε)) (hd : ∀ σ, d σ - d' σ = cond σ ε (-ε)) :
    ∀ n σ, powBits m d c n σ - powBits m d' c' n σ =
      (1 + m.η * ((1 + 2 * (m.β / m.η)) ^ n - 1)) * cond σ ε (-ε)
  | 0, σ => by simpa [powBits] using hd σ
  | n + 1, σ => by
    have h1 := lowBits_sub (m := m) h n σ
    have h2 := lowBits_sub (m := m) h n (!σ)
    have h3 : cond (!σ) ε (-ε) = -cond σ ε (-ε) := by cases σ <;> simp
    have h4 := powBits_sub hη h hd n σ
    have h5 : m.η * (m.β / m.η) = m.β := mul_div_cancel₀ _ hη
    rw [h3] at h2
    simp only [powBits, pow_succ]
    linear_combination h4 + m.β * h1 - m.β * h2 -
      2 * (1 + 2 * (m.β / m.η)) ^ n * cond σ ε (-ε) * h5

/-- If two sequences of positive numbers have the limits `2^a` and `2^a'` in the same units, the
difference of their logarithms has the limit `a' − a`.

* `v`, `v'`, `hv`, `hv'`: the two sequences; their numbers are positive
* `s`, `hs`: the units; they are positive
* `a`, `a'`, `h`, `h'`: the two limits in bits
* `r`: a factor for both logarithms (implicit)

The result is the limit, times the factor. -/
theorem bits_tends {v v' s : ℕ → ℝ} {a a' r : ℝ} (hv : ∀ j, 0 < v j) (hv' : ∀ j, 0 < v' j)
    (hs : ∀ j, 0 < s j) (h : Tendsto (fun j => v j * s j) atTop (𝓝 ((2 : ℝ) ^ a)))
    (h' : Tendsto (fun j => v' j * s j) atTop (𝓝 ((2 : ℝ) ^ a'))) :
    Tendsto (fun j => r * Real.logb 2 (v' j) - r * Real.logb 2 (v j)) atTop
      (𝓝 (r * (a' - a))) := by
  have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
  have l : ∀ {w : ℕ → ℝ} {b : ℝ}, Tendsto w atTop (𝓝 ((2 : ℝ) ^ b)) →
      Tendsto (fun j => Real.logb 2 (w j)) atTop (𝓝 b) := fun {w b} hw => by
    have := ((Real.continuousAt_log (u0 b).ne').tendsto.comp hw).div_const (Real.log 2)
    rwa [show Real.log (2 ^ b) / Real.log 2 = b from by
      rw [Real.log_rpow two_pos, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']] at this
  refine (((l h').sub (l h)).const_mul r).congr fun j => ?_
  rw [Real.logb_mul (hv' j).ne' (hs j).ne', Real.logb_mul (hv j).ne' (hs j).ne']
  ring

/-- In each of these worlds there is a consistent behaviour of the robot.

* `m`: the numbers of the metric (implicit)
* `d`, `c`: the part of the power and of the long-term level at the end that depends on the side

The result: a list of behaviours, one for each world. -/
theorem leapAt_policy (d c : Bool → ℝ) :
    ∃ p : ℕ → Sit Unit PlaceSt → Bool → ℝ, ∀ j, (leapAt m d c j).Consistent (p j) := by
  have h : ∀ j, ∃ p, (leapAt m d c j).Consistent p := fun j =>
    (consistent_exactly_one (N := leapAt m d c j) leaping_ok).imp fun _ h => h.1
  exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

/-- The differences of long-term level and power between two such worlds have the limits that the
numbers in bits have.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: these numbers of the metric are positive
* `d`, `d'`, `hd`, `hd'`: the part of the power at the end that depends on the side, in the two
  worlds; not negative
* `c`, `c'`: the part of the long-term level at the end that depends on the side, in the two worlds
* `p`, `p'`, `hp`, `hp'`: for each number `j` the behaviours of the robot in the two worlds; they
  are consistent
* `n`, `σ`: the number of moves left and the side

The result has the two limits. -/
theorem leap_apart (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {d d' c c' : Bool → ℝ} (hd : ∀ σ, 0 ≤ d σ) (hd' : ∀ σ, 0 ≤ d' σ)
    {p p' : ℕ → Sit Unit PlaceSt → Bool → ℝ} (hp : ∀ j, (leapAt m d c j).Consistent (p j))
    (hp' : ∀ j, (leapAt m d' c' j).Consistent (p' j)) (n : ℕ) (σ : Bool) :
    Tendsto (fun j => (leapAt m d' c' j).L (p' j) (sit ⟨n, σ, 0⟩) -
      (leapAt m d c j).L (p j) (sit ⟨n, σ, 0⟩)) atTop
        (𝓝 (lowBits m c' n σ - lowBits m c n σ)) ∧
    Tendsto (fun j => (leapAt m d' c' j).P (p' j) (sit ⟨n, σ, 0⟩) -
      (leapAt m d c j).P (p j) (sit ⟨n, σ, 0⟩)) atTop
        (𝓝 (powBits m d' c' n σ - powBits m d c n σ)) := by
  obtain ⟨h1, h2⟩ := leap_tends hζ hξ hη hβ hp₀ hω hd hp n σ 0
  obtain ⟨h1', h2'⟩ := leap_tends hζ hξ hη hβ hp₀ hω hd' hp' n σ 0
  have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
  have hP : ∀ {d c : Bool → ℝ} {q : Sit Unit PlaceSt → Bool → ℝ} (j : ℕ) (s : Sit Unit PlaceSt),
      (leapAt m d c j).P q s = 1 / m.ζ * Real.logb 2 ((leapAt m d c j).V q () s) := by
    intro d c q j s
    show levelP m.ξ (fun _ : Unit => (1 : ℝ)) (fun _ => levelI m.ζ ((leapAt m d c j).V q () s)) = _
    rw [levelP, Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num), levelI]
    field_simp
  constructor
  · have h := bits_tends (r := -(1 / m.η)) (fun j => VL_pos leaping_ok
      (leapAt_sound hζ hη hp₀ hω hd j)
      (consistent_laws leaping_ok (hp j)) _) (fun j => VL_pos leaping_ok
        (leapAt_sound hζ hη hp₀ hω hd' j) (consistent_laws leaping_ok (hp' j)) _)
          (fun j => u0 _) h2 h2'
    rw [show -(1 / m.η) * (-(m.η * lowBits m c' n σ) - -(m.η * lowBits m c n σ)) =
      lowBits m c' n σ - lowBits m c n σ by
        field_simp
        ring] at h
    exact h
  · have h := bits_tends (r := 1 / m.ζ) (fun j => zero_lt_one.trans_le (one_le_V leaping_ok
      (leapAt_sound hζ hη hp₀ hω hd j) (consistent_laws leaping_ok (hp j)) () _))
        (fun j => zero_lt_one.trans_le (one_le_V leaping_ok (leapAt_sound hζ hη hp₀ hω hd' j)
          (consistent_laws leaping_ok (hp' j)) () _)) (fun j => u0 _) h1 h1'
    rw [show 1 / m.ζ * (m.ζ * powBits m d' c' n σ - m.ζ * powBits m d c n σ) =
      powBits m d' c' n σ - powBits m d c n σ by field_simp] at h
    exact h.congr fun j => congrArg₂ (· - ·) (hP j _).symm (hP j _).symm

/-- The two worlds of the example: their values at the end differ by `ε₀` on one side and by `−ε₀`
on the other one.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `ε₀`, `h0`: how much the values at the end differ, in bits; not negative
* `j`: the number of the world

The result: the two worlds are close to each other, their numbers make sense, and the long-term
levels at the end differ by at most `ε₀`. -/
theorem leap_pair (hζ : 0 < m.ζ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ : ℝ}
    (h0 : 0 ≤ ε₀) (j : ℕ) :
    Near (leapAt m (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀) j)
        (leapAt m (fun σ => cond σ 0 ε₀) (fun σ => cond σ ε₀ 0) j) 0 ε₀ ∧
      (leapAt m (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀) j).Sound ∧
      (leapAt m (fun σ => cond σ 0 ε₀) (fun σ => cond σ ε₀ 0) j).Sound ∧
      ∀ s, Upto (m.η * ε₀) ((leapAt m (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀) j).edgeVL s)
        ((leapAt m (fun σ => cond σ 0 ε₀) (fun σ => cond σ ε₀ 0) j).edgeVL s) := by
  have hc : ∀ σ : Bool, 0 ≤ cond σ 0 ε₀ := fun σ => by cases σ <;> simp [h0]
  have hc' : ∀ σ : Bool, 0 ≤ cond σ ε₀ 0 := fun σ => by cases σ <;> simp [h0]
  have hb : ∀ σ : Bool, |cond σ ε₀ 0 - cond σ 0 ε₀| ≤ ε₀ := fun σ => by
    cases σ <;> simp [abs_of_nonneg h0]
  have hf : ∀ x : Place, |((j : ℝ) ^ 2 / m.η + cond x.side ε₀ 0) -
      ((j : ℝ) ^ 2 / m.η + cond x.side 0 ε₀)| ≤ ε₀ := fun x => by
    rw [add_sub_add_left_eq_sub]
    exact hb _
  have he : ∀ x : Place, |(cond x.side 0 ε₀ + x.away * (j / m.β)) -
      (cond x.side ε₀ 0 + x.away * (j / m.β))| ≤ ε₀ := fun x => by
    rw [add_sub_add_right_eq_sub, abs_sub_comm]
    exact hb _
  refine ⟨?_, leapAt_sound (d := fun σ => cond σ ε₀ 0) hζ hη hp₀ hω hc' j,
    leapAt_sound (d := fun σ => cond σ 0 ε₀) hζ hη hp₀ hω hc j, ?_⟩
  · unfold leapAt
    exact leaping_near hζ.le hη.le h0 hf he
  · intro s
    exact branching_edge (m := m) (e := fun x => cond x.side 0 ε₀ + x.away * (j / m.β))
      (e' := fun x => cond x.side ε₀ 0 + x.away * (j / m.β)) hη.le he h0 s

/-- The rank of a situation is the number of moves left.

* `m`: the numbers of the metric (implicit)
* `d`, `c`: the part of the power and of the long-term level at the end that depends on the side
* `j`: the number of the world
* `x`: the place

The result is the equation. -/
theorem leapAt_rank (d c : Bool → ℝ) (j : ℕ) (x : Place) :
    (leapAt m d c j).base.rank (sit x) = x.left := sit_rank (m := m) (e := fun _ => 0) x

/-- **The errors can come as close as one likes to `(1 + 2β/η)^n ε₀` bits for the long-term level
and to `(1 + η ((1 + 2β/η)^n − 1)) ε₀` bits for the power**, in the same two hierarchies and the
same situation, although all chances and times are the same and the values at the end differ by at
most `ε₀` bits.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: these numbers of the metric are positive
* `ε₀`, `h0`: how much the values at the end differ, in bits; not negative
* `n`: the number of moves left
* `B`, `hB`: a number below the first bound
* `B'`, `hB'`: a number below the second bound

The result: two hierarchies that are close to each other, the consistent behaviours in them, and a
situation with `n` moves left in which the long-term levels differ by more than `B` and the powers
by more than `B'`. -/
theorem errors_grow (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (n : ℕ) {B B' : ℝ}
    (hB : B < (1 + 2 * (m.β / m.η)) ^ n * ε₀)
    (hB' : B' < (1 + m.η * ((1 + 2 * (m.β / m.η)) ^ n - 1)) * ε₀) :
    ∃ N N' : OpenHier Unit Unit Bool Unit PlaceSt, N.par = m ∧ Near N N' 0 ε₀ ∧ N.Ok ∧ N'.Ok ∧
      N.Sound ∧ N'.Sound ∧ (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) ∧
        ∃ p p', N.Consistent p ∧ N'.Consistent p' ∧
          ∃ s, N.base.rank s = n ∧ B < N'.L p' s - N.L p s ∧ B' < N.P p s - N'.P p' s := by
  have hc : ∀ σ : Bool, 0 ≤ cond σ 0 ε₀ := fun σ => by cases σ <;> simp [h0]
  have hc' : ∀ σ : Bool, 0 ≤ cond σ ε₀ 0 := fun σ => by cases σ <;> simp [h0]
  have hu : ∀ σ : Bool, cond σ ε₀ 0 - cond σ 0 ε₀ = cond σ ε₀ (-ε₀) := fun σ => by
    cases σ <;> simp
  obtain ⟨p, hp⟩ := leapAt_policy (m := m) (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀)
  obtain ⟨p', hp'⟩ := leapAt_policy (m := m) (fun σ => cond σ 0 ε₀) (fun σ => cond σ ε₀ 0)
  obtain ⟨h1, h2⟩ := leap_apart hζ hξ hη hβ hp₀ hω hc' hc hp hp' n true
  rw [lowBits_sub hu] at h1
  have h3 := h2.neg
  rw [neg_sub, powBits_sub hη.ne' hu hu] at h3
  obtain ⟨j, hj1, hj2⟩ := ((h1.eventually (lt_mem_nhds hB)).and
    (h3.eventually (lt_mem_nhds hB'))).exists
  rw [neg_sub] at hj2
  obtain ⟨k1, k2, k3, k4⟩ := leap_pair (m := m) hζ hη hp₀ hω h0 j
  have k5 := leapAt_rank (m := m) (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀) j ⟨n, true, 0⟩
  exact ⟨_, _, rfl, k1, leaping_ok, leaping_ok, k2, k3, k4, p j, p' j, hp j, hp' j, _, k5, hj1, hj2⟩

end SafeAgents.Rough
