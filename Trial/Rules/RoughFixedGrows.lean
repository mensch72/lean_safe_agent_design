import Trial.Rules.RoughFixed
import Trial.Rules.RoughEvenGrows

/-!
# The same behaviour in two models that are close to each other: these bounds are the least ones

If chances and times differ by at most `ε` bits per move, the values at the edge by at most `ε₀`
bits, and the robot does the same in both hierarchies, then with `n ≥ 1` moves left the powers
differ by at most `ε₀ + n ε` bits (`near_fixed`) and the long-term levels by at most `ε₀ + max(n +
1/η, 1 + n/η) ε` bits (`near_lasting`).

* `fixedBounds_iff`: **these are the least bounds that depend only on the numbers of the metric, on
  `ε`, `ε₀` and `n`**, for all positive numbers of the metric. Worlds with one person, one model and
  a robot without any choice are enough to show it.
* `misplaced_open`: **there is no bound that depends only on how much chance is in the wrong
  place**, whatever the numbers of the metric are. If one model leaves out that a person can reach a
  place with the small chance `d`, the power can be wrong by as many bits as one likes, because the
  place can be one of great power.

## The examples

A place is the number of moves left and one of two sides. The robot has one action. The move from
the place `x` takes the time `D x` and leads to `next x`. The person can reach one waypoint, `way
x`, with the chance `q x`. At the end the power is `f` and the long-term level is `e` (`lane`).

* `longWay`: the errors of the chances add up. The waypoint is the place to which the move leads.
  The person succeeds with the chance `2^(−(j + a))`, and at the end both values are `(n + 2) j +
  b`. If `j` is large, the power with `k` moves left is nearly `(n + 2 − k) j + b + k (w − a)` with
  a constant `w`. It is lowest before the first move, and so the long-term level depends only on
  this moment and on the time that this move takes (`longWay_tends`).
* `shortWay`: the errors of the times add up. The waypoints are at the end of the play. With one
  move left the waypoint has less power than with more moves left. So the power is lowest before the
  last move, and the long-term level depends only on this moment, on the time of the last move and
  on the discounts of the moves before it (`shortWay_tends`).

In the first example, errors of `ε` bits in all chances and in the time of the first move, and an
error of `ε₀` at the end, make `ε₀ + n ε + ε/η` bits. In the second one the chance of the last move
adds `ε` and each of the `n` times adds `ε/η`, which makes `ε₀ + ε + n ε/η` bits. These are limits
for large `j`.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained OpenHier Filter Topology

/-- **One person, one model, and a robot with a single action.** The move from the place `x` takes
the time `D x` and leads to `next x`. The person can reach the waypoint `way x` with the chance `q
x`, which takes them the time 1. At the end the power is `f` and the long-term level is `e`.

* `m`: the numbers of the metric
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits

The result is the hierarchy with its numbers. -/
noncomputable def lane (m : MetricPar) (way next : Place → Place) (q D f e : Place → ℝ) :
    OpenHier Unit Unit Unit Unit PlaceSt where
  base :=
    { model := fun _ =>
        { terminal := fun x => decide (x.left = 0)
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ x => {(none, way x)}
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := fun _ => Finset.univ
          moveLawOf := fun x _ => Meas.pure (D x, next x)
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
  aimOf _ _ x _ _ := q x • Meas.pure 1
  par := m
  edgeV := (branching m f).edgeV
  edgeVL := (branching m e).edgeVL

/-- A map of places leads to places with fewer moves left.

* `g`: the map

The result is a statement about the map. -/
def Down (g : Place → Place) : Prop := ∀ x, x.left ≠ 0 → (g x).left < x.left

variable {m : MetricPar} {way next : Place → Place} {q q' D D' f f' e e' : Place → ℝ}
  {p : Sit Unit PlaceSt → Unit → ℝ} {ε ε₀ : ℝ}

/-- Where a model hands over, it is a place without moves left, below another situation.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `s`, `μ`, `h`: a situation and the law of its hand-over

The result is the form of the situation and of the law. -/
theorem lane_hand {s : Sit Unit PlaceSt} {μ : Meas ℝ (Sit Unit PlaceSt)}
    (h : (lane m way next q D f e).base.hand s = some μ) :
    ∃ (x : Place) (j : Σ i, PlaceSt i) (up : Sit Unit PlaceSt), x.left = 0 ∧
      s = (⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up ∧
        μ = Meas.pure ((⟨(), x⟩ : Σ i, PlaceSt i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] =>
    by_cases hx : x.left = 0 <;>
      exact absurd h (by simp [hand, enterStep, exitStep, lane, hx])
  | ⟨_, x⟩ :: j :: up =>
    by_cases hx : x.left = 0
    · refine ⟨x, j, up, hx, rfl, ?_⟩
      have h1 : (lane m way next q D f e).base.hand ((⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up) =
          some (Meas.pure ((⟨(), x⟩ : Σ i, PlaceSt i) :: up)) := by
        simp [hand, exitStep, lane, hx, Meas.map, Meas.pure]
      exact (Option.some.inj (h1.symm.trans h)).symm
    · exact absurd h (by simp [hand, enterStep, lane, hx])

/-- In a situation that consists of one place there is no hand-over.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `x`: the place

The result is the equation. -/
theorem lane_sit (x : Place) : (lane m way next q D f e).base.hand (sit x) = none := by
  by_cases hx : x.left = 0 <;> simp [hand, enterStep, exitStep, lane, sit, hx]

/-- The rank of a situation is the number of moves left.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `x`: the place

The result is the equation. -/
theorem lane_rank (x : Place) : (lane m way next q D f e).base.rank (sit x) = x.left := by
  simp [lane, sit]

/-- The hierarchy ends: each move leads to a situation of lower rank, and the robot always has an
action.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `hw`, `hn`: both the waypoint and the next place have fewer moves left

The result is `OpenHier.Ok`. -/
theorem lane_ok (hw : Down way) (hn : Down next) : (lane m way next q D f e).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := lane_hand hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    simp only [lane, List.map_cons, List.sum_cons]
    omega
  way i x up hh ht _ y hy := by
    obtain rfl := Finset.mem_singleton.1 hy
    have hx : x.left ≠ 0 := by simpa [lane] using ht
    exact Nat.add_lt_add_right (hw x hx) _
  act i x up hh ht a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    have hx : x.left ≠ 0 := by simpa [lane] using ht
    exact Nat.add_lt_add_right (hn x hx) _
  menu s hs he := ⟨(), by
    match s with
    | [] => exact absurd he (by simp [atEdge])
    | ⟨_, x⟩ :: up => exact Finset.mem_univ _⟩

/-- The numbers of the hierarchy make sense: weights are not negative, chances add up to 1, and so
on.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `hζ`, `hp`, `hω`: these numbers of the metric are positive
* `hq`, `hD`, `hf`: chances, times and the powers at the end are not negative

The result is `OpenHier.Sound`. -/
theorem lane_sound (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hq : ∀ x, 0 ≤ q x)
    (hD : ∀ x, 0 ≤ D x) (hf : ∀ x, 0 ≤ f x) : (lane m way next q D f e).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp.le
  zeta := hζ
  humans _ := zero_lt_one
  aim i h x y a := fun d => by
    show 0 ≤ (q x • Meas.pure (1 : ℝ) : Meas ℝ ℝ) d
    rw [Finsupp.smul_apply]
    exact mul_nonneg (hq x) ((Meas.isProb_pure (K := ℝ) (1 : ℝ)).1 d)
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ x _ a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact hD x
  handed s μ hμ := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := lane_hand hμ
    exact Meas.isProb_pure _
  rate := hω
  one_le_edge j s := (branching_sound (e := f) hζ hp hω hf).one_le_edge j s
  edge_pos s := by
    match s with
    | [] => exact zero_lt_one
    | ix :: _ => exact Real.rpow_pos_of_pos two_pos _

/-- **Two such hierarchies are close to each other if their numbers are**: the chances, what the
time of a move makes of a rate and of a later value, and the values at the end.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `q'`, `D`, `D'`: the chances to reach the waypoint, and the times of the moves, in both
  hierarchies
* `f`, `f'`, `e`, `e'`: the powers and the long-term levels at the end, in bits, in both hierarchies
* `hζ`, `hη`: these numbers of the metric are not negative
* `ε`, `hε`: how much chances and times differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the end differ, in bits; not negative
* `hq'`: the chances differ by at most `ε` bits
* `hs`, `hg`: so do the discounted times and the discounts of the moves
* `hf`, `he`: the powers and the long-term levels at the end differ by at most `ε₀`

The result is `Near`. -/
theorem lane_near (hζ : 0 ≤ m.ζ) (hη : 0 ≤ m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (hq' : ∀ x, Upto ε (q x) (q' x))
    (hs : ∀ x, Upto ε (stayExp m.ωr (D x)) (stayExp m.ωr (D' x)))
    (hg : ∀ x, Upto ε (expFactor m.ωr (D x)) (expFactor m.ωr (D' x)))
    (hf : ∀ x, |f x - f' x| ≤ ε₀) (he : ∀ x, |e x - e' x| ≤ ε₀) :
    Near (lane m way next q D f e) (lane m way next q' D' f' e') ε ε₀ := by
  have key : ∀ x : ℝ, Upto 0 x x := fun x => ⟨by simp, by simp⟩
  have h1 := branching_near (m := m) hζ hη h0 hf
  have h2 := branching_near (m := m) hζ hη h0 he
  refine ⟨rfl, rfl, fun s => Iff.rfl, fun s μ μ' k1 k2 a => ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ x _ _ => ?_, fun _ x _ _ _ u v hu hv => ?_,
    fun _ x _ _ _ v hv => ?_, fun j s => h1.edgeV j s, fun s => h2.edgeVL s⟩
  · obtain rfl : μ = μ' := Option.some.inj (k1.symm.trans k2)
    have : 0 ≤ μ a := by
      obtain ⟨x, j, up, hx, rfl, rfl⟩ := lane_hand k1
      exact (Meas.isProb_pure (K := ℝ) _).1 a
    exact upto_self (mul_nonneg (le_min hζ zero_le_one) hε) this
  · show Upto ε (Meas.expect (q x • Meas.pure 1) _) (Meas.expect (q' x • Meas.pure 1) _)
    rw [Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, smul_eq_mul, smul_eq_mul,
      mul_comm (q x), mul_comm (q' x)]
    exact (hq' x).const_mul (Real.exp_pos _).le
  · show Upto ε (Meas.expect (Meas.pure (D x, next x)) _)
      (Meas.expect (Meas.pure (D' x, next x)) _)
    rw [Meas.expect_pure, Meas.expect_pure, mul_comm (expFactor _ _), mul_comm (expFactor _ _)]
    exact ((hs x).const_mul hu).add ((hg x).const_mul (hv _))
  · show Upto ε (Meas.expect (Meas.pure (D x, next x)) _)
      (Meas.expect (Meas.pure (D' x, next x)) _)
    rw [Meas.expect_pure, Meas.expect_pure]
    exact upto_self hε (hv _)

/-- The robot takes its only action for sure.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `p`, `hp`: the behaviour of the robot; it is a law on the actions
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem lane_laws (hp : (lane m way next q D f e).Laws p) {x : Place} (hx : x.left ≠ 0) :
    p (sit x) () = 1 := by
  have h := (hp (sit x) ⟨lane_sit x, by simp [atEdge, lane, sit, hx]⟩).2
  have e1 : (lane m way next q D f e).base.menuAt (sit x) = (Finset.univ : Finset Unit) := rfl
  rw [e1] at h
  simpa using h

/-- To take the only action for sure is a behaviour.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits

The result is `Laws`. -/
theorem lane_policy : (lane m way next q D f e).Laws fun _ _ => 1 := fun s hs => by
  refine ⟨fun _ => zero_le_one, ?_⟩
  match s, hs with
  | [], hs => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, _ =>
    have e1 : (lane m way next q D f e).base.menuAt (ix :: up) = (Finset.univ : Finset Unit) := rfl
    rw [e1]
    simp

/-- What the person can reach, before a move: 1 plus the term of the only waypoint.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `hw`, `hn`: both the waypoint and the next place have fewer moves left
* `p`, `hp`: the behaviour of the robot; it is a law on the actions
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem lane_V (hw : Down way) (hn : Down next) (hp : (lane m way next q D f e).Laws p) {x : Place}
    (hx : x.left ≠ 0) : (lane m way next q D f e).V p () (sit x) =
      1 + termReal m.ζ (1 / m.p₀) (q x * expFactor m.ωH 1) *
        (lane m way next q D f e).V p () (sit (way x)) := by
  have h1 : ∑ a : Unit, p (sit x) a * Meas.expect ((lane m way next q D f e).aimOf () () x
      (none, way x) a) (expFactor m.ωH) = q x * expFactor m.ωH 1 := by
    rw [Fintype.sum_unique, lane_laws hp hx, one_mul]
    show Meas.expect (q x • Meas.pure 1) _ = _
    rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
  have h2 : ((lane m way next q D f e).base.model ()).ways () x = {(none, way x)} := rfl
  have h3 : ((lane m way next q D f e).base.model ()).wayW () (none, way x) = 1 := by
    simp [WayModel.wayW, lane]
  rw [sit, V_move (lane_ok hw hn) p () (lane_sit x) (by simp [lane, hx]), h2,
    Finset.sum_singleton, h3]
  exact congrArg (fun y => 1 + termReal m.ζ (1 / m.p₀) y *
    (lane m way next q D f e).V p () (sit (way x))) h1

/-- The long-term count before a move: the count of the present power for the time of the move, plus
the discounted count after it.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `hw`, `hn`: both the waypoint and the next place have fewer moves left
* `p`, `hp`: the behaviour of the robot; it is a law on the actions
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem lane_VL (hw : Down way) (hn : Down next) (hp : (lane m way next q D f e).Laws p)
    {x : Place} (hx : x.left ≠ 0) : (lane m way next q D f e).VL p (sit x) =
      (2 : ℝ) ^ (-(m.η * (lane m way next q D f e).P p (sit x))) * stayExp m.ωr (D x) +
        expFactor m.ωr (D x) * (lane m way next q D f e).VL p (sit (next x)) := by
  have h2 : ((lane m way next q D f e).base.model ()).robotMenu x = (Finset.univ : Finset Unit) :=
    rfl
  rw [sit, VL_move (lane_ok hw hn) p (lane_sit x) (by simp [lane, hx]), h2, Fintype.sum_unique]
  have h3 := lane_laws hp hx
  rw [sit] at h3
  show p _ () * Meas.expect (Meas.pure (D x, next x)) _ = _
  rw [h3, one_mul, Meas.expect_pure]
  rfl

/-- With one person, the power is the level of what this person can reach.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `p`: the behaviour of the robot (implicit)
* `hξ`: the exponent for the persons is not 0
* `s`: the situation

The result is the equation. -/
theorem lane_P (hξ : m.ξ ≠ 0) (s : Sit Unit PlaceSt) : (lane m way next q D f e).P p s =
    levelI m.ζ ((lane m way next q D f e).V p () s) := by
  show levelP m.ξ (fun _ : Unit => (1 : ℝ))
    (fun _ => levelI m.ζ ((lane m way next q D f e).V p () s)) = _
  rw [levelP, Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- At the end, power and long-term level are the given numbers.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `p`: the behaviour of the robot (implicit)
* `x`, `hx`: a place without moves left
* `hζ`, `hξ`, `hη`: these numbers of the metric are not 0

The result is the two equations. -/
theorem lane_end {x : Place} (hζ : m.ζ ≠ 0) (hξ : m.ξ ≠ 0) (hη : m.η ≠ 0) (hx : x.left = 0) :
    (lane m way next q D f e).P p (sit x) = f x ∧
      (lane m way next q D f e).L p (sit x) = e x := by
  have h1 : (lane m way next q D f e).base.atEdge (sit x) = true := by simp [atEdge, lane, sit, hx]
  constructor
  · rw [lane_P hξ, V_edge p () (lane_sit x) h1]
    show levelI m.ζ ((2 : ℝ) ^ (m.ζ * f x)) = _
    rw [levelI, Real.logb_rpow two_pos (by norm_num)]
    field_simp
  · rw [L_eq, VL_edge p (lane_sit x) h1]
    show levelL m.η ((2 : ℝ) ^ (-(m.η * e x))) = _
    rw [levelL, Real.logb_rpow two_pos (by norm_num)]
    field_simp

/-- **The power before a move**, from the power at the waypoint and the chance to reach it, in bits.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `hζ`, `hξ`: `ζ` is positive, `ξ` is not 0
* `hw`, `hn`: both the waypoint and the next place have fewer moves left
* `hN`: the numbers of the hierarchy make sense
* `p`, `hp`: the behaviour of the robot; it is a law on the actions
* `x`, `hx`: a place with at least one move left
* `hq`: the chance is positive

The result is the equation. -/
theorem lane_power (hζ : 0 < m.ζ) (hξ : m.ξ ≠ 0) (hw : Down way) (hn : Down next)
    (hN : (lane m way next q D f e).Sound) (hp : (lane m way next q D f e).Laws p) {x : Place}
    (hx : x.left ≠ 0) (hq : 0 < q x) : (lane m way next q D f e).P p (sit x) =
      levelI m.ζ (1 + pathFactor m * (2 : ℝ) ^ (m.ζ *
        ((lane m way next q D f e).P p (sit (way x)) + Real.logb 2 (q x)))) := by
  have v0 : 0 < (lane m way next q D f e).V p () (sit (way x)) :=
    zero_lt_one.trans_le (one_le_V (lane_ok hw hn) hN hp () _)
  have h2 := two_rpow_levelI hζ.ne' v0
  have h3 : (2 : ℝ) ^ (m.ζ * Real.logb 2 (q x)) = q x ^ m.ζ := by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hq]
  have hE : 0 < expFactor m.ωH 1 := Real.exp_pos _
  rw [lane_P hξ, lane_P hξ, mul_add, Real.rpow_add two_pos, h2, h3, lane_V hw hn hp hx, termReal,
    pathFactor, Real.mul_rpow hq.le hE.le]
  refine congrArg (fun y => levelI m.ζ (1 + y)) ?_
  ring

/-- **The long-term level before a move**, from the power now and the level after the move.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `D`: the chance to reach the waypoint, and the time that the move takes
* `f`, `e`: the power and the long-term level at the end, in bits
* `hη`: the exponent of the long-term level is not 0
* `hw`, `hn`: both the waypoint and the next place have fewer moves left
* `hN`: the numbers of the hierarchy make sense
* `p`, `hp`: the behaviour of the robot; it is a law on the actions
* `x`, `hx`: a place with at least one move left

The result is the equation. -/
theorem lane_long (hη : m.η ≠ 0) (hw : Down way) (hn : Down next)
    (hN : (lane m way next q D f e).Sound) (hp : (lane m way next q D f e).Laws p) {x : Place}
    (hx : x.left ≠ 0) : (lane m way next q D f e).L p (sit x) =
      levelL m.η ((2 : ℝ) ^ (-(m.η * (lane m way next q D f e).P p (sit x))) *
        stayExp m.ωr (D x) + expFactor m.ωr (D x) *
          (2 : ℝ) ^ (-(m.η * (lane m way next q D f e).L p (sit (next x))))) := by
  have l0 := VL_pos (lane_ok hw hn) hN hp (sit (next x))
  have h1 : (2 : ℝ) ^ (-(m.η * (lane m way next q D f e).L p (sit (next x)))) =
      (lane m way next q D f e).VL p (sit (next x)) := by
    have h2 := rpow_level l0 hη 1
    rw [Real.rpow_one, one_mul, neg_mul] at h2
    exact h2.symm
  rw [h1, L_eq, lane_VL hw hn hp hx]
  rfl

/-- If the level `y` is far above `i`, the count of the lower one decides: the level of `2^(−ηi) s +
g 2^(−ηy)` is nearly `i − (1/η) log₂ s`.

* `s`, `hs`: the factor of the lower level; positive
* `g`, `hg`: the factor of the higher level; not negative
* `η`, `hη`: the exponent; positive
* `i`, `y`, `h`: two lists of levels; `y − i` tends to infinity

The result is the limit. -/
theorem stay_tends {s g η : ℝ} (hs : 0 < s) (hη : 0 < η) (hg : 0 ≤ g) {i y : ℕ → ℝ}
    (h : Tendsto (fun j => y j - i j) atTop atTop) :
    Tendsto (fun j => levelL η ((2 : ℝ) ^ (-(η * i j)) * s + g * (2 : ℝ) ^ (-(η * y j))) - i j)
      atTop (𝓝 (-(1 / η) * Real.logb 2 s)) := by
  refine (low_tends (h := fun _ => 1) hs hη (fun _ => zero_le_one) (fun _ => le_rfl) h h hg).congr
    fun j => ?_
  rw [sub_self, zero_mul, add_zero, one_mul]

/-- The time during which the discount is `c`.

* `m`: the numbers of the metric
* `c`: the discount

The result is a time. -/
noncomputable def timeOf (m : MetricPar) (c : ℝ) : ℝ := -Real.log c / m.ωr

/-- This time is not negative.

* `m`: the numbers of the metric (implicit)
* `hω`: the rate of the discount is positive
* `c`, `h0`, `h1`: the discount; between 0 and 1

The result is the inequality. -/
theorem timeOf_nonneg (hω : 0 < m.ωr) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ timeOf m c :=
  div_nonneg (neg_nonneg.2 (Real.log_nonpos h0 h1)) hω.le

/-- The discount during this time is `c`.

* `m`: the numbers of the metric (implicit)
* `hω`: the rate of the discount is positive
* `c`, `h0`: the discount; positive

The result is the equation. -/
theorem expFactor_timeOf (hω : 0 < m.ωr) {c : ℝ} (h0 : 0 < c) :
    expFactor m.ωr (timeOf m c) = c := by
  rw [expFactor, timeOf, mul_div_cancel₀ _ hω.ne', neg_neg, Real.exp_log h0]

/-- A rate of 1 during this time is worth `(1 − c)/ω_r`.

* `m`: the numbers of the metric (implicit)
* `hω`: the rate of the discount is positive
* `c`, `h0`: the discount; positive

The result is the equation. -/
theorem stayExp_timeOf (hω : 0 < m.ωr) {c : ℝ} (h0 : 0 < c) :
    stayExp m.ωr (timeOf m c) = (1 - c) / m.ωr := by
  rw [stayExp, expFactor_timeOf hω h0]

/-- The numbers `1/2` and `2^(−ε)/2` differ by at most `ε` bits.

* `ε`, `hε`: the error in bits; not negative

The result is the statement about the two numbers. -/
theorem half_less (hε : 0 ≤ ε) : Upto ε (1 / 2) ((2 : ℝ) ^ (-ε) / 2) := by
  have h1 := Real.one_le_rpow one_le_two hε
  have h2 : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have h3 : (0 : ℝ) < 2 ^ (-ε) := Real.rpow_pos_of_pos two_pos _
  constructor <;> nlinarith

/-- The numbers `1/2` and `1 − 2^(−ε)/2` differ by at most `ε` bits.

* `ε`, `hε`: the error in bits; not negative

The result is the statement about the two numbers. -/
theorem half_more (hε : 0 ≤ ε) : Upto ε (1 / 2) (1 - (2 : ℝ) ^ (-ε) / 2) := by
  have h1 := Real.one_le_rpow one_le_two hε
  have h2 : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have h3 : (0 : ℝ) < 2 ^ (-ε) := Real.rpow_pos_of_pos two_pos _
  constructor <;> nlinarith [sq_nonneg ((2 : ℝ) ^ ε - 1)]

/-- The next place on the same side.

* `x`: the place

The result is a place. -/
def Place.on (x : Place) : Place := x.next true

/-- It has fewer moves left.

The result is `Down`. -/
theorem on_down : Down Place.on := fun x hx => by
  rw [Place.on, Place.next_left]
  exact Nat.sub_lt (Nat.pos_of_ne_zero hx) one_pos

/-- **First example, world number `j`**: the waypoint is the place to which the move leads, and the
person gets there with the chance `2^(−(j + a))`. At the end power and long-term level are `(n + 2)
j + b`.

* `m`: the numbers of the metric
* `n`: the number of moves in this world
* `a`: the chance to reach the next place is `2^(−(j + a))`
* `b`: both values at the end are `(n + 2) j + b`
* `c`: the discount during a move
* `j`: the number of the world

The result is the hierarchy with its numbers. -/
noncomputable def longWay (m : MetricPar) (n : ℕ) (a b c : ℝ) (j : ℕ) :
    OpenHier Unit Unit Unit Unit PlaceSt :=
  lane m Place.on Place.on (fun _ => (2 : ℝ) ^ (-(j + a))) (fun _ => timeOf m c)
    (fun _ => (n + 2) * j + b) fun _ => (n + 2) * j + b

/-- The numbers of these hierarchies make sense.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hp`, `hω`: these numbers of the metric are positive
* `n`: the number of moves in this world (implicit)
* `a`: the chance to reach the next place is `2^(−(j + a))` (implicit)
* `b`, `hb`: both values at the end are `(n + 2) j + b`; `b` is not negative
* `c`, `hc`, `hc1`: the discount during a move; between 0 and 1
* `j`: the number of the world

The result is `OpenHier.Sound`. -/
theorem longWay_sound (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) {n : ℕ} {a b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hc1 : c < 1) (j : ℕ) : (longWay m n a b c j).Sound :=
  lane_sound hζ hp hω (fun _ => (Real.rpow_pos_of_pos two_pos _).le)
    (fun _ => timeOf_nonneg hω hc.le hc1.le) fun _ => by positivity

/-- **The limits in the first example**, with `k` moves left and without the term `(n + 2 − k) j`:
the power tends to `b + k (w − a)` with `w = pathBits m`. The long-term level tends to the same
number at the end, and otherwise it is less by `(1/η) log₂ ((1 − c)/ω_r)`, which comes from the time
of the next move.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `n`: the number of moves in this world (implicit)
* `a`: the chance to reach the next place is `2^(−(j + a))` (implicit)
* `b`, `hb`: both values at the end are `(n + 2) j + b`; `b` is not negative
* `c`, `hc`, `hc1`: the discount during a move; between 0 and 1
* `k`: the number of moves left; at most `n`

The result is the two limits. -/
theorem longWay_tends (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {n : ℕ} {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hc1 : c < 1) : ∀ k ≤ n,
    Tendsto (fun j : ℕ => (longWay m n a b c j).P (fun _ _ => 1) (sit ⟨k, true, 0⟩) -
        (n + 2 - k) * j) atTop (𝓝 (b + k * (pathBits m - a))) ∧
      Tendsto (fun j : ℕ => (longWay m n a b c j).L (fun _ _ => 1) (sit ⟨k, true, 0⟩) -
        (n + 2 - k) * j) atTop (𝓝 (b + k * (pathBits m - a) -
          if k = 0 then 0 else 1 / m.η * Real.logb 2 ((1 - c) / m.ωr)))
  | 0, _ => by
    have h1 : ∀ j : ℕ, (longWay m n a b c j).P (fun _ _ => 1) (sit ⟨0, true, 0⟩) -
        (n + 2 - (0 : ℕ)) * j = b := fun j => by
      rw [longWay, (lane_end hζ.ne' hξ.ne' hη.ne' rfl).1]
      push_cast
      ring
    have h2 : ∀ j : ℕ, (longWay m n a b c j).L (fun _ _ => 1) (sit ⟨0, true, 0⟩) -
        (n + 2 - (0 : ℕ)) * j = b := fun j => by
      rw [longWay, (lane_end hζ.ne' hξ.ne' hη.ne' rfl).2]
      push_cast
      ring
    have h3 : b + ((0 : ℕ) : ℝ) * (pathBits m - a) = b := by simp
    rw [h3, ite_eq_left rfl, sub_zero]
    exact ⟨tendsto_const_nhds.congr fun j => (h1 j).symm,
      tendsto_const_nhds.congr fun j => (h2 j).symm⟩
  | k + 1, hk => by
    obtain ⟨hP, hL⟩ := longWay_tends hζ hξ hη hp₀ hω hb hc hc1 k (Nat.le_of_succ_le hk) (a := a)
    have hS := longWay_sound (n := n) (a := a) hζ hp₀ hω hb hc hc1
    have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hA : 0 < pathFactor m := mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _)
      (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    have far : ∀ (z : ℕ → ℝ) (u v : ℝ), 1 ≤ u → Tendsto (fun j : ℕ => z j - u * j) atTop (𝓝 v) →
        Tendsto z atTop atTop := fun z u v hu hz => by
      refine (hz.add_atTop (hj.const_mul_atTop (zero_lt_one.trans_le hu))).congr fun j => ?_
      ring
    have lab : Place.on ⟨k + 1, true, 0⟩ = ⟨k, true, 0⟩ := rfl
    have eP : ∀ j : ℕ, (longWay m n a b c j).P (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩) =
        levelI m.ζ (1 + pathFactor m * (2 : ℝ) ^ (m.ζ *
          ((longWay m n a b c j).P (fun _ _ => 1) (sit ⟨k, true, 0⟩) - (j + a)))) := fun j => by
      have h := lane_power hζ hξ.ne' on_down on_down (hS j) lane_policy
        (x := ⟨k + 1, true, 0⟩) (Nat.succ_ne_zero k) (Real.rpow_pos_of_pos two_pos _)
      rw [lab, Real.logb_rpow two_pos (by norm_num)] at h
      exact h
    have eL : ∀ j : ℕ, (longWay m n a b c j).L (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩) =
        levelL m.η ((2 : ℝ) ^ (-(m.η *
          (longWay m n a b c j).P (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩))) * ((1 - c) / m.ωr) +
            c * (2 : ℝ) ^ (-(m.η *
              (longWay m n a b c j).L (fun _ _ => 1) (sit ⟨k, true, 0⟩)))) := fun j => by
      have h := lane_long hη.ne' on_down on_down (hS j) lane_policy
        (x := ⟨k + 1, true, 0⟩) (Nat.succ_ne_zero k)
      rw [lab, stayExp_timeOf hω hc, expFactor_timeOf hω hc] at h
      exact h
    have hP1 : Tendsto (fun j : ℕ => (longWay m n a b c j).P (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩) -
        (n + 2 - (k + 1 : ℕ)) * j) atTop (𝓝 (b + (k + 1 : ℕ) * (pathBits m - a))) := by
      have h1 : Tendsto (fun j : ℕ => (longWay m n a b c j).P (fun _ _ => 1) (sit ⟨k, true, 0⟩) -
          (j + a) - (n + 1 - k) * j) atTop (𝓝 (b + k * (pathBits m - a) - a)) := by
        refine (hP.sub_const a).congr fun j => ?_
        ring
      have h2 := (level_tends hA hζ (far _ _ _ (by linarith) h1)).add h1
      refine (h2.congr fun j => ?_).trans_eq ?_
      · rw [eP]
        push_cast
        ring
      · rw [pathBits]
        push_cast
        ring_nf
    refine ⟨hP1, ?_⟩
    have h3 : Tendsto (fun j : ℕ => (longWay m n a b c j).L (fun _ _ => 1) (sit ⟨k, true, 0⟩) -
        (longWay m n a b c j).P (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩)) atTop atTop := by
      refine far _ 1 _ le_rfl ((hL.sub hP1).congr fun j => ?_)
      push_cast
      ring
    have hs : 0 < (1 - c) / m.ωr := div_pos (sub_pos.2 hc1) hω
    have h4 := (stay_tends hs hη hc.le h3).add hP1
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    refine (h4.congr fun j => ?_).trans_eq ?_
    · rw [eL]
      ring
    · ring_nf

/-- The waypoint of the second example: a place at the end, on the side `true` if one move is left
and on the side `false` if there are more.

* `x`: the place before the move

The result is a place. -/
def Place.aside (x : Place) : Place := ⟨0, decide (x.left = 1), 0⟩

/-- It has fewer moves left.

The result is `Down`. -/
theorem aside_down : Down Place.aside := fun _ hx => Nat.pos_of_ne_zero hx

/-- **Second example, world number `j`**: the waypoints are places at the end, and the person gets
there with the chance `2^(−(j + a))`. The values at the end are `2 j + b` on the main side, where
the play ends, too, and `4 j` on the other side.

* `m`: the numbers of the metric
* `a`: the chance to reach the waypoint is `2^(−(j + a))`
* `b`: at the end of the main way both values are `2 j + b`
* `c`, `d`: the discount during the last move, and during each earlier move
* `j`: the number of the world

The result is the hierarchy with its numbers. -/
noncomputable def shortWay (m : MetricPar) (a b c d : ℝ) (j : ℕ) :
    OpenHier Unit Unit Unit Unit PlaceSt :=
  lane m Place.aside Place.on (fun _ => (2 : ℝ) ^ (-(j + a)))
    (fun x => timeOf m (if x.left = 1 then c else d))
    (fun x => if x.side then 2 * j + b else 4 * j) fun x => if x.side then 2 * j + b else 4 * j

/-- The numbers of these hierarchies make sense.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hp`, `hω`: these numbers of the metric are positive
* `a`: the chance to reach the waypoint is `2^(−(j + a))` (implicit)
* `b`, `hb`: at the end of the main way both values are `2 j + b`; `b` is not negative
* `c`, `hc`, `hc1`: the discount during the last move; between 0 and 1
* `d`, `hd`, `hd1`: the discount during each earlier move; between 0 and 1
* `j`: the number of the world

The result is `OpenHier.Sound`. -/
theorem shortWay_sound (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) {a b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hc1 : c < 1) (hd : 0 < d) (hd1 : d < 1) (j : ℕ) :
    (shortWay m a b c d j).Sound :=
  lane_sound hζ hp hω (fun _ => (Real.rpow_pos_of_pos two_pos _).le)
    (fun x => by
      split_ifs
      · exact timeOf_nonneg hω hc.le hc1.le
      · exact timeOf_nonneg hω hd.le hd1.le)
    fun x => by split_ifs <;> positivity

/-- **The limit in the second example**: with `k + 1` moves left and without the term `j`, the
long-term level tends to `b − a + w − (1/η) log₂ ((1 − c)/ω_r) − k (1/η) log₂ d` with `w = pathBits
m`. So it depends on the time of the last move, and each earlier move adds what its discount makes
in bits.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `a`: the chance to reach the waypoint is `2^(−(j + a))` (implicit)
* `b`, `hb`: at the end of the main way both values are `2 j + b`; `b` is not negative
* `c`, `hc`, `hc1`: the discount during the last move; between 0 and 1
* `d`, `hd`, `hd1`: the discount during each earlier move; between 0 and 1
* `k`: the number of moves before the last one

The result is the limit. -/
theorem shortWay_tends (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hc1 : c < 1) (hd : 0 < d)
    (hd1 : d < 1) : ∀ k : ℕ,
    Tendsto (fun j : ℕ => (shortWay m a b c d j).L (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩) - j)
      atTop (𝓝 (b - a + pathBits m - 1 / m.η * Real.logb 2 ((1 - c) / m.ωr) -
        k * (1 / m.η * Real.logb 2 d))) := by
  have hS := shortWay_sound (a := a) hζ hp₀ hω hb hc hc1 hd hd1
  have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : 0 < pathFactor m := mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _)
    (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have far : ∀ (z : ℕ → ℝ) (u v : ℝ), 1 ≤ u → Tendsto (fun j : ℕ => z j - u * j) atTop (𝓝 v) →
      Tendsto z atTop atTop := fun z u v hu hz => by
    refine (hz.add_atTop (hj.const_mul_atTop (zero_lt_one.trans_le hu))).congr fun j => ?_
    ring
  have stop : ∀ (σ : Bool) (j : ℕ),
      (shortWay m a b c d j).P (fun _ _ => 1) (sit ⟨0, σ, 0⟩) = (if σ then 2 * j + b else 4 * j) ∧
        (shortWay m a b c d j).L (fun _ _ => 1) (sit ⟨0, σ, 0⟩) =
          if σ then 2 * j + b else 4 * j := fun σ j => lane_end hζ.ne' hξ.ne' hη.ne' rfl
  have eP : ∀ (k j : ℕ), (shortWay m a b c d j).P (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩) =
      levelI m.ζ (1 + pathFactor m * (2 : ℝ) ^ (m.ζ *
        ((if k = 0 then 2 * j + b else 4 * j) - (j + a)))) := fun k j => by
    have h := lane_power hζ hξ.ne' aside_down on_down (hS j) lane_policy
      (x := ⟨k + 1, true, 0⟩) (Nat.succ_ne_zero k) (Real.rpow_pos_of_pos two_pos _)
    have h1 := (stop (decide (k + 1 = 1)) j).1
    rw [Real.logb_rpow two_pos (by norm_num)] at h
    refine h.trans (congrArg (fun y => levelI m.ζ (1 + pathFactor m * (2 : ℝ) ^ (m.ζ *
      (y + -(j + a))))) (h1.trans ?_))
    simp
  have eL : ∀ (k j : ℕ), (shortWay m a b c d j).L (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩) =
      levelL m.η ((2 : ℝ) ^ (-(m.η *
        (shortWay m a b c d j).P (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩))) *
          ((1 - if k = 0 then c else d) / m.ωr) + (if k = 0 then c else d) *
            (2 : ℝ) ^ (-(m.η * (shortWay m a b c d j).L (fun _ _ => 1) (sit ⟨k, true, 0⟩)))) :=
    fun k j => by
      have hcd : 0 < if k = 0 then c else d := by split_ifs <;> assumption
      have h := lane_long hη.ne' aside_down on_down (hS j) lane_policy
        (x := ⟨k + 1, true, 0⟩) (Nat.succ_ne_zero k)
      have h1 : (if k + 1 = 1 then c else d) = if k = 0 then c else d := by simp
      rw [show Place.on ⟨k + 1, true, 0⟩ = ⟨k, true, 0⟩ from rfl, h1, stayExp_timeOf hω hcd,
        expFactor_timeOf hω hcd] at h
      exact h
  intro k
  induction k with
  | zero =>
    have h1 : Tendsto (fun j : ℕ => ((2 * j + b) - (j + a) : ℝ) - 1 * j) atTop (𝓝 (b - a)) :=
      tendsto_const_nhds.congr fun j => by ring
    have h2 := (level_tends hA hζ (far _ 1 _ le_rfl h1)).add h1
    have h3 : Tendsto (fun j : ℕ => (shortWay m a b c d j).P (fun _ _ => 1)
        (sit ⟨0 + 1, true, 0⟩) - 1 * j) atTop (𝓝 (pathBits m + (b - a))) := by
      refine h2.congr fun j => ?_
      rw [eP, ite_eq_left rfl]
      ring
    have h4 : Tendsto (fun j : ℕ => (shortWay m a b c d j).L (fun _ _ => 1) (sit ⟨0, true, 0⟩) -
        (shortWay m a b c d j).P (fun _ _ => 1) (sit ⟨0 + 1, true, 0⟩)) atTop atTop := by
      refine far _ 1 _ le_rfl ((tendsto_const_nhds (x := b)).sub h3 |>.congr fun j => ?_)
      rw [(stop true j).2, ite_eq_left rfl]
      ring
    have h5 := (stay_tends (div_pos (sub_pos.2 hc1) hω) hη hc.le h4).add h3
    refine (h5.congr fun j => ?_).trans_eq ?_
    · rw [eL, ite_eq_left rfl]
      ring
    · push_cast
      ring_nf
  | succ k ih =>
    have h1 : Tendsto (fun j : ℕ => (4 * j - (j + a) : ℝ) - 3 * j) atTop (𝓝 (-a)) :=
      tendsto_const_nhds.congr fun j => by ring
    have h2 := (level_tends hA hζ (far _ 3 _ (by norm_num) h1)).add h1
    have h3 : Tendsto (fun j : ℕ => (shortWay m a b c d j).P (fun _ _ => 1)
        (sit ⟨k + 1 + 1, true, 0⟩) - 3 * j) atTop (𝓝 (pathBits m + -a)) := by
      refine h2.congr fun j => ?_
      rw [eP, ite_eq_right (Nat.succ_ne_zero k)]
      ring
    have h4 : Tendsto (fun j : ℕ => (shortWay m a b c d j).P (fun _ _ => 1)
        (sit ⟨k + 1 + 1, true, 0⟩) -
          (shortWay m a b c d j).L (fun _ _ => 1) (sit ⟨k + 1, true, 0⟩)) atTop atTop := by
      refine far _ 2 _ one_le_two ((h3.sub ih).congr fun j => ?_)
      ring
    have h5 := (stay_tends hd hη (div_pos (sub_pos.2 hd1) hω).le h4).add ih
    refine (h5.congr fun j => ?_).trans_eq ?_
    · rw [eL (k + 1), ite_eq_right (Nat.succ_ne_zero k), mul_comm ((1 - d) / m.ωr),
        mul_comm d, add_comm]
      ring
    · push_cast
      ring_nf

/-- Two lists of numbers bound the errors of the long-term level and of the power for each pair of
hierarchies with one person, one model and a robot without a choice like this: chances and times
differ by at most `ε` bits, the values at the edge by at most `ε₀` bits, and the robot does the same
in both.

* `m`: the numbers of the metric
* `ε`: how much chances and times of a move differ, in bits
* `ε₀`: how much the values at the edge differ, in bits
* `E`, `F`: for each number of moves left, a bound for the long-term level and one for the power

The result is the statement about the two lists. -/
def FixedBounds (m : MetricPar) (ε ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  ∀ N N' : OpenHier Unit Unit Unit Unit PlaceSt, N.par = m → Near N N' ε ε₀ → N.Ok →
    N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
      ∀ p, N.Laws p → ∀ s,
        |N.L p s - N'.L p s| ≤ E (N.base.rank s) ∧ |N.P p s - N'.P p s| ≤ F (N.base.rank s)

/-- The long-term counts at the edge differ by at most `η ε₀` bits if the levels at the end differ
by at most `ε₀`.

* `m`: the numbers of the metric (implicit)
* `way`, `next`: the waypoint of the person, and the place to which the move leads
* `q`, `q'`, `D`, `D'`: the chances to reach the waypoint, and the times of the moves, in both
  hierarchies
* `f`, `f'`, `e`, `e'`: the powers and the long-term levels at the end, in bits, in both hierarchies
* `he`: the long-term levels at the end differ by at most `ε₀`
* `hη`: the exponent of the long-term level is not negative
* `ε₀`, `h0`: the error at the end in bits; not negative
* `s`: the situation

The result is the statement about the two counts. -/
theorem lane_edge (he : ∀ x, |e x - e' x| ≤ ε₀) (hη : 0 ≤ m.η) (h0 : 0 ≤ ε₀)
    (s : Sit Unit PlaceSt) : Upto (m.η * ε₀) ((lane m way next q D f e).edgeVL s)
      ((lane m way next q' D' f' e').edgeVL s) := by
  match s with
  | [] => exact upto_self (mul_nonneg hη h0) zero_le_one
  | ix :: _ =>
    refine upto_two_rpow ?_
    rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_nonneg hη, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (he ix.2) hη

/-- How much two times differ in bits, given by their discounts: what a rate of 1 during the time is
worth, and the discount itself.

* `m`: the numbers of the metric (implicit)
* `ε`: the error in bits (implicit)
* `hω`: the rate of the discount is positive
* `c`, `c'`, `hc`, `hc'`: the discounts during the two times; positive
* `h1`: `1 − c` and `1 − c'` differ by at most `ε` bits
* `h2`: so do `c` and `c'`

The result is the two statements. -/
theorem time_upto (hω : 0 < m.ωr) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h1 : Upto ε (1 - c) (1 - c')) (h2 : Upto ε c c') :
    Upto ε (stayExp m.ωr (timeOf m c)) (stayExp m.ωr (timeOf m c')) ∧
      Upto ε (expFactor m.ωr (timeOf m c)) (expFactor m.ωr (timeOf m c')) := by
  rw [stayExp_timeOf hω hc, stayExp_timeOf hω hc', expFactor_timeOf hω hc,
    expFactor_timeOf hω hc', div_eq_inv_mul, div_eq_inv_mul]
  exact ⟨h1.const_mul (inv_pos.2 hω).le, h2⟩

/-- The chances of the examples with `a = ε` and with `a = 0` differ by at most `ε` bits.

* `ε`, `hε`: the error in bits; not negative
* `j`: the number of the world

The result is the statement about the two chances. -/
theorem way_upto (hε : 0 ≤ ε) (j : ℕ) :
    Upto ε ((2 : ℝ) ^ (-((j : ℝ) + ε))) ((2 : ℝ) ^ (-((j : ℝ) + 0))) :=
  upto_two_rpow (by rw [neg_sub_neg, add_sub_add_left_eq_sub, zero_sub, abs_neg, abs_of_nonneg hε])

/-- What the time with the discount `1 − 2^(−ε)/2` is worth has `ε` bits less than the time with the
discount `1/2`.

* `m`: the numbers of the metric (implicit)
* `ε`: the error in bits (implicit)
* `hω`: the rate of the discount is positive

The result is the equation. -/
theorem log_less (hω : 0 < m.ωr) : Real.logb 2 ((2 : ℝ) ^ (-ε) / 2 / m.ωr) =
    -ε + Real.logb 2 ((1 - 1 / 2) / m.ωr) := by
  have h1 : (2 : ℝ) ^ (-ε) / 2 / m.ωr = (2 : ℝ) ^ (-ε) * ((1 - 1 / 2) / m.ωr) := by ring
  rw [h1, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' (div_pos (by norm_num) hω).ne',
    Real.logb_rpow two_pos (by norm_num)]

/-- **The least bounds if the robot does the same in both hierarchies.** Two lists of numbers bound
the errors if and only if they are nowhere below `lasting`, that is `ε₀ + max(n + 1/η, 1 + n/η) ε`
for `n ≥ 1`, for the long-term level, and nowhere below `ε₀ + n ε` for the power.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `E`, `F`: for each number of moves left, a bound for the long-term level and one for the power

The result is the equivalence. -/
theorem fixedBounds_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {E F : ℕ → ℝ} :
    FixedBounds m ε ε₀ E F ↔ ∀ n : ℕ, lasting m ε ε₀ n ≤ E n ∧ ε₀ + n * ε ≤ F n := by
  refine ⟨fun hE n => ?_, fun h N N' h1 h2 h3 h4 h5 h6 h7 p hp s => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = (2 : ℝ) ^ (-ε) / 2 := ⟨_, rfl⟩
    have u0 : 0 < u := by rw [hu]; exact half_pos (Real.rpow_pos_of_pos two_pos _)
    have u1 : u ≤ 1 / 2 := by
      have := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hε)
      rw [hu]
      linarith
    have less : Upto ε (1 / 2) u := hu ▸ half_less hε
    have more : Upto ε (1 / 2) (1 - u) := hu ▸ half_more hε
    have less' : Upto ε (1 - 1 / 2) u := by norm_num at less ⊢; exact less
    have more' : Upto ε (1 - 1 / 2) (1 - u) := by norm_num at more ⊢; exact more
    have less'' : Upto ε (1 - 1 / 2) (1 - (1 - u)) := by rw [sub_sub_cancel]; exact less'
    have lu : Real.logb 2 (u / m.ωr) = -ε + Real.logb 2 ((1 - 1 / 2) / m.ωr) := hu ▸ log_less hω
    have t1 := longWay_tends hζ hξ hη hp₀ hω (n := n) (a := ε) le_rfl one_half_pos
      one_half_lt_one n le_rfl
    have t2 := longWay_tends hζ hξ hη hp₀ hω (n := n) (a := 0) h0 (by linarith : 0 < 1 - u)
      (by linarith) n le_rfl
    have far := time_upto (m := m) hω one_half_pos (by linarith : 0 < 1 - u) less'' more
    have near := time_upto (m := m) hω one_half_pos u0 more' less
    have a1 : ∀ x : ℝ, |x + 0 - (x + ε₀)| ≤ ε₀ := fun x => by
      rw [add_sub_add_left_eq_sub, zero_sub, abs_neg, abs_of_nonneg h0]
    have key : ∀ j : ℕ, |(longWay m n ε 0 (1 / 2) j).L (fun _ _ => 1) (sit ⟨n, true, 0⟩) -
        (longWay m n 0 ε₀ (1 - u) j).L (fun _ _ => 1) (sit ⟨n, true, 0⟩)| ≤ E n ∧
        |(longWay m n ε 0 (1 / 2) j).P (fun _ _ => 1) (sit ⟨n, true, 0⟩) -
          (longWay m n 0 ε₀ (1 - u) j).P (fun _ _ => 1) (sit ⟨n, true, 0⟩)| ≤ F n := fun j => by
      have h := hE (longWay m n ε 0 (1 / 2) j) (longWay m n 0 ε₀ (1 - u) j) rfl
        (lane_near hζ.le hη.le hε h0 (fun _ => way_upto hε j) (fun _ => far.1) (fun _ => far.2)
          (fun _ => a1 _) fun _ => a1 _) (lane_ok on_down on_down) (lane_ok on_down on_down)
            (longWay_sound hζ hp₀ hω le_rfl one_half_pos one_half_lt_one j)
              (longWay_sound hζ hp₀ hω h0 (by linarith) (by linarith) j)
                (lane_edge (fun _ => a1 _) hη.le h0) _ lane_policy (sit ⟨n, true, 0⟩)
      have hr : (longWay m n ε 0 (1 / 2) j).base.rank (sit ⟨n, true, 0⟩) = n := lane_rank _
      rwa [hr] at h
    constructor
    · cases n with
      | zero =>
        refine le_of_eq_of_le ?_ (le_of_tendsto' (t2.2.sub t1.2) fun j => ?_)
        · simp [lasting]
        · rw [sub_sub_sub_cancel_right]
          exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (key j).1)
      | succ k =>
        have hl : lasting m ε ε₀ (k + 1) = max (ε₀ + (((k + 1 : ℕ) : ℝ) + 1 / m.η) * ε)
            (ε₀ + (1 + ((k + 1 : ℕ) : ℝ) / m.η) * ε) := by
          rw [lasting, max_mul_of_nonneg _ _ hε, max_add_add_left]
        rw [hl]
        refine max_le ?_ ?_
        · refine le_of_eq_of_le ?_ (le_of_tendsto' (t2.2.sub t1.2) fun j => ?_)
          · rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k),
              sub_sub_cancel, lu]
            ring
          · rw [sub_sub_sub_cancel_right]
            exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (key j).1)
        · have s1 := shortWay_tends hζ hξ hη hp₀ hω (a := ε) le_rfl one_half_pos one_half_lt_one
            one_half_pos one_half_lt_one k
          have s2 := shortWay_tends hζ hξ hη hp₀ hω (a := 0) h0 (by linarith : 0 < 1 - u)
            (by linarith) u0 (by linarith) k
          have time : ∀ x : Place,
              Upto ε (stayExp m.ωr (timeOf m (if x.left = 1 then (1 / 2 : ℝ) else 1 / 2)))
                (stayExp m.ωr (timeOf m (if x.left = 1 then 1 - u else u))) ∧
              Upto ε (expFactor m.ωr (timeOf m (if x.left = 1 then (1 / 2 : ℝ) else 1 / 2)))
                (expFactor m.ωr (timeOf m (if x.left = 1 then 1 - u else u))) := fun x => by
            by_cases hx : x.left = 1
            · rw [ite_eq_left hx, ite_eq_left hx]
              exact far
            · rw [ite_eq_right hx, ite_eq_right hx]
              exact near
          have a2 : ∀ (j : ℕ) (x : Place), |(if x.side then 2 * (j : ℝ) + 0 else 4 * j) -
              if x.side then 2 * (j : ℝ) + ε₀ else 4 * j| ≤ ε₀ := fun j x => by
            split_ifs
            · exact a1 _
            · simpa using h0
          refine le_of_eq_of_le ?_ (le_of_tendsto' (s2.sub s1) fun j => ?_)
          · have lu' : Real.logb 2 u = -ε + Real.logb 2 (1 / 2) := by
              have h1 : u = (2 : ℝ) ^ (-ε) * (1 / 2) := by rw [hu]; ring
              rw [h1, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' (by norm_num),
                Real.logb_rpow two_pos (by norm_num)]
            rw [sub_sub_cancel, lu, lu']
            push_cast
            ring
          · rw [sub_sub_sub_cancel_right]
            have h := hE (shortWay m ε 0 (1 / 2) (1 / 2) j) (shortWay m 0 ε₀ (1 - u) u j) rfl
              (lane_near hζ.le hη.le hε h0 (fun _ => way_upto hε j) (fun x => (time x).1)
                (fun x => (time x).2) (a2 j) (a2 j)) (lane_ok aside_down on_down)
                  (lane_ok aside_down on_down) (shortWay_sound hζ hp₀ hω le_rfl one_half_pos
                    one_half_lt_one one_half_pos one_half_lt_one j)
                      (shortWay_sound hζ hp₀ hω h0 (by linarith) (by linarith) u0 (by linarith) j)
                        (lane_edge (a2 j) hη.le h0) _ lane_policy (sit ⟨k + 1, true, 0⟩)
            have hr : (shortWay m ε 0 (1 / 2) (1 / 2) j).base.rank (sit ⟨k + 1, true, 0⟩) = k + 1 :=
              lane_rank _
            rw [hr] at h
            exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le h.1)
    · refine le_of_eq_of_le ?_ (le_of_tendsto' (t2.1.sub t1.1) fun j => ?_)
      · ring
      · rw [sub_sub_sub_cancel_right]
        exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (key j).2)
  · obtain rfl := h1
    exact ⟨(near_lasting h2 h7 h3 h4 h5 h6 hξ hη hε h0 hp s).trans (h _).1,
      (near_fixed h2 h3 h4 h5 h6 hξ hη hε h0 hp s).2.1.trans (h _).2⟩

/-- **No bound in terms of misplaced chance.** One hierarchy says that the person can reach a place
with the chance `d`, the other one that they cannot reach it, and nothing else is different. For
each number `B` the place can have so much power that the first hierarchy gives more than `B` bits
before the move, while the second one gives 0.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hp₀`, `hω`: these numbers of the metric are positive
* `d`, `hd`: the chance that one of the models leaves out; positive
* `B`: the number of bits

The result: the power `c` at this place, with the two statements. -/
theorem misplaced_open (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {d : ℝ} (hd : 0 < d) (B : ℝ) : ∃ c : ℝ, 0 ≤ c ∧
      (lane m Place.on Place.on (fun _ => 0) (fun _ => 1) (fun _ => c) fun _ => c).P
        (fun _ _ => 1) (sit ⟨1, true, 0⟩) = 0 ∧
      B < (lane m Place.on Place.on (fun _ => d) (fun _ => 1) (fun _ => c) fun _ => c).P
        (fun _ _ => 1) (sit ⟨1, true, 0⟩) := by
  have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : 0 < pathFactor m := mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _)
    (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hX := tendsto_atTop_add_const_right atTop (Real.logb 2 d) hj
  have h1 := (level_tends hA hζ hX).add_atTop hX
  obtain ⟨j, hB⟩ := (h1.eventually_gt_atTop B).exists
  refine ⟨j, Nat.cast_nonneg j, ?_, ?_⟩
  · rw [lane_P hξ.ne', lane_V on_down on_down lane_policy (Nat.succ_ne_zero 0), zero_mul, termReal,
      Real.zero_rpow hζ.ne', mul_zero, zero_mul, add_zero, levelI, Real.logb_one, mul_zero]
  · have hS : (lane m Place.on Place.on (fun _ => d) (fun _ => 1) (fun _ => (j : ℝ))
        fun _ => (j : ℝ)).Sound := lane_sound hζ hp₀ hω (fun _ => hd.le)
          (fun _ => zero_le_one) fun _ => Nat.cast_nonneg j
    rw [lane_power hζ hξ.ne' on_down on_down hS lane_policy (Nat.succ_ne_zero 0) hd,
      (lane_end (x := Place.on ⟨1, true, 0⟩) hζ.ne' hξ.ne' hη.ne' rfl).1]
    rwa [sub_add_cancel] at hB

end SafeAgents.Rough
