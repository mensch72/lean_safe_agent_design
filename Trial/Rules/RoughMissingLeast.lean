import Trial.Rules.RoughMissing

/-!
# Missing waypoints and misplaced chance: the bounds cannot be better

`RoughMissing.lean` shows: if in each move the waypoints that a model lacks make up at most the
share `δ` of the count, the power of a person is wrong by at most `n log₂ (1/(1 − δ))/ζ` bits with
at most `n` moves left. For misplaced chance the bound is `n log₂ (1/(1 − δ))/min(ζ, 1)` bits. This
file shows that no smaller numbers of bits will do, for all positive numbers of the metric
(`missingBound_iff`, `misplacedBound_iff`).

**The example.** A corridor has `n` halls one after the other, and there is much to do at its end.
From each hall two doors lead to the next one. A person who wants to go through the left door
succeeds with the chance `q_left`, through the right one with the chance `q_right`.

* *Missing waypoints*: a model does not know the right doors. If the two chances are `(1 − δ)^(1/ζ)`
  and `δ^(1/ζ)`, the right door makes up at most the share `δ` of the count in every hall. But
  behind each hall the same thing is missing again. If there is more and more to do at the end, the
  count of the model is nearly `(1 − δ)^n` times the right one.
* *Misplaced chance*: for `ζ ≥ 1` only the left door is there, and a model takes the chance to get
  through it for `1 − δ` times what it is. For `ζ ≤ 1` the model knows the right doors, but believes
  that nobody gets through them.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained OpenHier Finset Filter Topology

/-- **A corridor with two doors in every hall.** The state of the only model is the number of halls
that are left. There is one person, and the robot has a single action. Every move takes the time 1.

* `m`: the numbers of the metric
* `B`: the doors: the left one (`true`), the right one (`false`), or both
* `q`: the chance to get through a door if one aims at it
* `v`: the count at the end of the corridor

The result is the hierarchy with its numbers. -/
noncomputable def corridor (m : MetricPar) (B : Finset Bool) (q : Bool → ℝ) (v : ℝ) :
    OpenHier Unit Bool Unit Unit fun _ => ℕ where
  base :=
    { model := fun _ =>
        { terminal := fun x => decide (x = 0)
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ x => B.map ⟨fun b => (some b, x - 1), fun _ _ h =>
            Option.some.inj (congrArg Prod.fst h)⟩
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := fun _ => Finset.univ
          moveLawOf := fun x _ => Meas.pure (1, x - 1)
          rank := fun x => x }
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => match s with
        | [] => 0
        | ix :: up => ix.2 + (up.map fun ix => ix.2 + 1).sum }
  aimOf _ _ _ y _ := (y.1.elim 0 q) • Meas.pure 1
  par := m
  edgeV _ _ := v
  edgeVL _ := 1

variable {m : MetricPar} {B : Finset Bool} {q q' : Bool → ℝ} {v : ℝ}

/-- where the model of the corridor hands over, no hall is left, below another situation.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)
* `s`, `μ`: a situation and the law of its hand-over (implicit)
* `h`: there is a hand-over

The result is the form of the situation and of the law. -/
theorem corridor_hand {s : Sit Unit fun _ => ℕ} {μ : Meas ℝ (Sit Unit fun _ => ℕ)}
    (h : (corridor m B q v).base.hand s = some μ) :
    ∃ (j : Σ _ : Unit, ℕ) (up : Sit Unit fun _ => ℕ), s = ⟨(), 0⟩ :: j :: up ∧
      μ = Meas.pure (⟨(), 0⟩ :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] =>
    by_cases hx : x = 0 <;> exact absurd h (by simp [hand, enterStep, exitStep, corridor, hx])
  | ⟨_, x⟩ :: j :: up =>
    by_cases hx : x = 0
    · subst hx
      refine ⟨j, up, rfl, ?_⟩
      have h1 : (corridor m B q v).base.hand (⟨(), 0⟩ :: j :: up) =
          some (Meas.pure (⟨(), 0⟩ :: up)) := by
        simp [hand, exitStep, corridor, Meas.map, Meas.pure]
      exact (Option.some.inj (h1.symm.trans h)).symm
    · exact absurd h (by simp [hand, enterStep, corridor, hx])

/-- the corridor ends, and the robot always has an action.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)

The result is `OpenHier.Ok`. -/
theorem corridor_ok : (corridor m B q v).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨j, up, rfl, rfl⟩ := corridor_hand hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    simp only [corridor, List.map_cons, List.sum_cons]
    omega
  way i x up hh ht _ y hy := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 hy
    have hx : x ≠ 0 := by simpa [corridor] using ht
    exact Nat.add_lt_add_right (Nat.sub_lt (Nat.pos_of_ne_zero hx) one_pos) _
  act i x up hh ht a _ k hk := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hk)
    have hx : x ≠ 0 := by simpa [corridor] using ht
    exact Nat.add_lt_add_right (Nat.sub_lt (Nat.pos_of_ne_zero hx) one_pos) _
  menu s hs he := ⟨(), by
    match s with
    | [] => exact absurd he (by simp [atEdge])
    | ⟨_, x⟩ :: up => exact Finset.mem_univ _⟩

/-- the numbers of the corridor make sense.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)
* `hζ`, `hp`, `hω`: these numbers of the metric are positive
* `hq`: the chances are not negative
* `hv`: the count at the end is at least 1

The result is `OpenHier.Sound`. -/
theorem corridor_sound (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hq : ∀ b, 0 ≤ q b)
    (hv : 1 ≤ v) : (corridor m B q v).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp.le
  zeta := hζ
  humans _ := zero_lt_one
  aim i h x y a := fun d => by
    show 0 ≤ ((y.1.elim 0 q) • Meas.pure (1 : ℝ) : Meas ℝ ℝ) d
    rw [Finsupp.smul_apply]
    refine mul_nonneg ?_ ((Meas.isProb_pure (K := ℝ) (1 : ℝ)).1 d)
    cases y.1 with
    | none => exact le_rfl
    | some b => exact hq b
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ x _ a _ k hk := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hk)
    exact zero_le_one
  handed s μ hμ := by
    obtain ⟨j, up, rfl, rfl⟩ := corridor_hand hμ
    exact Meas.isProb_pure _
  rate := hω
  one_le_edge _ _ := hv
  edge_pos _ := zero_lt_one

/-- to take the only action for sure is a behaviour.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)

The result is `OpenHier.Laws`. -/
theorem corridor_laws : (corridor m B q v).Laws fun _ _ => 1 := fun s hs => by
  refine ⟨fun _ => zero_le_one, ?_⟩
  match s, hs with
  | [], hs => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, _ =>
    have e1 : (corridor m B q v).base.menuAt (ix :: up) = (Finset.univ : Finset Unit) := rfl
    rw [e1]
    simp

/-- what a goal behind a door is multiplied with, apart from the chance of the door.

* `m`: the numbers of the metric

The result is a number. -/
noncomputable def doorFactor (m : MetricPar) : ℝ :=
  (1 / m.p₀) ^ (1 - m.ζ) * expFactor m.ωH 1 ^ m.ζ

/-- it is positive.

* `m`: the numbers of the metric (implicit)
* `hp`: the yardstick is positive

The result is the inequality. -/
theorem doorFactor_pos (hp : 0 < m.p₀) : 0 < doorFactor m :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)

/-- the discounted chance of a door.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)
* `x`: the number of halls that are left
* `b`: the door

The result: the chance of the door, times the discount for the time 1. -/
theorem corridor_aim (x : ℕ) (b : Bool) :
    (corridor m B q v).aimAt (fun _ => 1) () ⟨(), x⟩ (some b, x - 1) =
      q b * expFactor m.ωH 1 := by
  show ∑ a ∈ (Finset.univ : Finset Unit), _ = _
  rw [Fintype.sum_unique, one_mul]
  show Meas.expect (q b • Meas.pure 1) _ = _
  rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
  rfl

/-- every door has the volume 1.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)
* `y`: the door and the next hall

The result is the equation. -/
theorem corridor_volume (y : Option Bool × ℕ) :
    ((corridor m B q v).base.model ()).wayW () y = 1 := by
  cases h : y.1 <;> simp [WayModel.wayW, corridor, h]

/-- the count over chosen doors, before a move.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)
* `hq`: the chances are not negative
* `W`: a count for each situation after the move
* `x`, `up`: the situation: the number of halls that are left, and what lies above
* `C`: the chosen doors

The result: 1 plus the sum over the doors. -/
theorem corridor_over (hq : ∀ b, 0 ≤ q b) (W : Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ)
    (up : Sit Unit fun _ => ℕ) (C : Finset Bool) :
    (corridor m B q v).stepOver (fun _ => 1) W () ⟨(), x⟩ up
      (((corridor m C q v).base.model ()).ways () x) =
        1 + doorFactor m * (∑ b ∈ C, q b ^ m.ζ) * W (⟨(), x - 1⟩ :: up) := by
  have h1 : ((corridor m C q v).base.model ()).ways () x =
      C.map ⟨fun b => (some b, x - 1), fun _ _ h => Option.some.inj (congrArg Prod.fst h)⟩ := rfl
  rw [stepOver, h1, sum_map, mul_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  have h2 := corridor_aim (m := m) (B := B) (q := q) (v := v) x b
  have e0 : 0 ≤ expFactor m.ωH 1 := (Real.exp_pos _).le
  show termReal m.ζ (((corridor m B q v).base.model ()).wayW () (some b, x - 1) / m.p₀)
    ((corridor m B q v).aimAt (fun _ => 1) () ⟨(), x⟩ (some b, x - 1)) *
      W (⟨(), x - 1⟩ :: up) = _
  rw [h2, corridor_volume, termReal, Real.mul_rpow (hq b) e0, doorFactor]
  ring

/-- a move begins exactly where halls are left.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)
* `ix`, `up`: the situation (implicit)
* `h`: a move begins there

The result: at least one hall is left. -/
theorem corridor_moves {ix : Σ _ : Unit, ℕ} {up : Sit Unit fun _ => ℕ}
    (h : (corridor m B q v).Moves (ix :: up)) : ix.2 ≠ 0 := by
  have := h.2
  simpa [atEdge, corridor] using this

/-- **the count in the corridor**: with one hall more, 1 plus a multiple of the count after it.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)
* `hq`: the chances are not negative
* `k`: the number of halls that are left after the move

The result is the equation. -/
theorem corridor_count (hq : ∀ b, 0 ≤ q b) (k : ℕ) :
    (corridor m B q v).V (fun _ _ => 1) () [⟨(), k + 1⟩] =
      1 + doorFactor m * (∑ b ∈ B, q b ^ m.ζ) *
        (corridor m B q v).V (fun _ _ => 1) () [⟨(), k⟩] := by
  have hM : (corridor m B q v).Moves [⟨(), k + 1⟩] :=
    ⟨by simp [hand, enterStep, corridor], by simp [atEdge, corridor]⟩
  rw [V_stepOver corridor_ok hM ()]
  exact corridor_over hq _ _ _ B

/-- at the end of the corridor the count is `v`.

* `m`, `B`, `q`, `v`: the numbers of the corridor (implicit)

The result is the equation. -/
theorem corridor_end : (corridor m B q v).V (fun _ _ => 1) () [⟨(), 0⟩] = v :=
  V_edge _ _ (by simp [hand, exitStep, corridor]) (by simp [atEdge, corridor])

/-- **the count in a long corridor with very much to do at its end**: the count at the end times the
`k`-th power of what one hall makes of it.

* `m`, `B`, `q`: the numbers of the corridor (implicit)
* `hq`: the chances are not negative
* `k`: the number of halls

The result: the count, divided by the one at the end, tends to this power. -/
theorem corridor_tendsto (hq : ∀ b, 0 ≤ q b) (k : ℕ) :
    Tendsto (fun v : ℝ => (corridor m B q v).V (fun _ _ => 1) () [⟨(), k⟩] / v) atTop
      (𝓝 ((doorFactor m * ∑ b ∈ B, q b ^ m.ζ) ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv
    rw [corridor_end, div_self hv.ne']
  | succ k ih =>
    have h1 := tendsto_inv_atTop_zero.add (ih.const_mul (doorFactor m * ∑ b ∈ B, q b ^ m.ζ))
    rw [zero_add, ← pow_succ'] at h1
    refine h1.congr fun v => ?_
    rw [corridor_count hq]
    ring

/-- **how far the powers in two corridors are apart** if there is very much to do at the end.

* `m`, `B`, `q`, `q'`: the numbers of the corridors (implicit)
* `B'`: the doors of the second corridor (implicit)
* `hp`: the yardstick is positive
* `hq`, `hq'`: the chances are not negative
* `h1`, `h2`: some door can be passed in each corridor
* `n`: the number of halls

The result: the difference of the two powers tends to `n` times the difference of one hall. -/
theorem corridor_apart {B' : Finset Bool} (hp : 0 < m.p₀) (hq : ∀ b, 0 ≤ q b)
    (hq' : ∀ b, 0 ≤ q' b) (h1 : 0 < ∑ b ∈ B, q b ^ m.ζ) (h2 : 0 < ∑ b ∈ B', q' b ^ m.ζ) (n : ℕ) :
    Tendsto (fun v : ℝ => levelI m.ζ ((corridor m B q v).V (fun _ _ => 1) () [⟨(), n⟩]) -
        levelI m.ζ ((corridor m B' q' v).V (fun _ _ => 1) () [⟨(), n⟩])) atTop
      (𝓝 (n * (1 / m.ζ * -Real.logb 2 ((∑ b ∈ B', q' b ^ m.ζ) / ∑ b ∈ B, q b ^ m.ζ)))) := by
  have f0 := doorFactor_pos hp
  have a1 := corridor_tendsto (m := m) (B := B) hq n
  have a2 := corridor_tendsto (m := m) (B := B') hq' n
  have p1 : 0 < (doorFactor m * ∑ b ∈ B, q b ^ m.ζ) ^ n := pow_pos (mul_pos f0 h1) n
  have p2 : 0 < (doorFactor m * ∑ b ∈ B', q' b ^ m.ζ) ^ n := pow_pos (mul_pos f0 h2) n
  have b1 := (a1.logb (b := 2) p1.ne').sub (a2.logb (b := 2) p2.ne')
  have b2 := b1.const_mul (1 / m.ζ)
  have e1 : 1 / m.ζ * (Real.logb 2 ((doorFactor m * ∑ b ∈ B, q b ^ m.ζ) ^ n) -
      Real.logb 2 ((doorFactor m * ∑ b ∈ B', q' b ^ m.ζ) ^ n)) =
        n * (1 / m.ζ * -Real.logb 2 ((∑ b ∈ B', q' b ^ m.ζ) / ∑ b ∈ B, q b ^ m.ζ)) := by
    rw [Real.logb_pow, Real.logb_pow, Real.logb_mul f0.ne' h1.ne', Real.logb_mul f0.ne' h2.ne',
      Real.logb_div h2.ne' h1.ne']
    ring
  rw [e1] at b2
  refine b2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, a1.eventually (lt_mem_nhds p1),
    a2.eventually (lt_mem_nhds p2)] with v hv c1 c2
  have d1 := (div_pos_iff_of_pos_right hv).1 c1
  have d2 := (div_pos_iff_of_pos_right hv).1 c2
  rw [Real.logb_div d1.ne' hv.ne', Real.logb_div d2.ne' hv.ne', levelI, levelI]
  ring

/-- two corridors differ only in what the person can reach.

* `m`, `B`, `q`, `q'`, `v`: the numbers of the corridors (implicit)
* `B'`: the doors of the second one (implicit)

The result is `SameWorld`. -/
theorem corridor_world {B' : Finset Bool} :
    SameWorld (corridor m B q v) (corridor m B' q' v) where
  zeta := rfl
  xi := rfl
  eta := rfl
  beta := rfl
  walk := rfl
  rate := rfl
  humans := rfl
  hand s := by
    match s with
    | [] => rfl
    | _ :: [] => rfl
    | _ :: _ :: _ => rfl
  terminal _ _ := rfl
  menu _ _ := rfl

/-- **The bounds that hold for all pairs of hierarchies in which the waypoints that differ make up
at most the share `δ` of the count**, if they depend only on the numbers of the metric, on `δ` and
on the number of moves left.

* `m`: the numbers of the metric
* `δ`: the share
* `E`: a bound in bits for the power of a person, for each number of moves left

The result is a statement about `E`. The pairs are those with one person, one model whose states are
numbers, two own actions and a robot with a single action. -/
def MissingBound (m : MetricPar) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ (N N' : OpenHier Unit Bool Unit Unit fun _ => ℕ) (p : Sit Unit (fun _ => ℕ) → Unit → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound → N.Laws p → OtherWays N N' p δ 0 0 →
      ∀ s, |levelI m.ζ (N.V p () s) - levelI m.ζ (N'.V p () s)| ≤ E (N'.base.rank s)

/-- a bound for every `v` is a bound for the limit.

* `f`: the errors, for each amount of what there is to do at the end (implicit)
* `L`, `b`: their limit, and the bound (implicit)
* `hf`: they tend to the limit
* `h`: from the amount 1 on the bound holds

The result: the limit is at most the bound. -/
theorem limit_le {f : ℝ → ℝ} {L b : ℝ} (hf : Tendsto f atTop (𝓝 L)) (h : ∀ v, 1 ≤ v → |f v| ≤ b) :
    L ≤ b :=
  le_of_tendsto hf (by
    filter_upwards [eventually_ge_atTop 1] with v hv using (le_abs_self _).trans (h v hv))

/-- the two corridors in which one does not know the right doors.

* `m`, `v`: the numbers of the corridor (implicit)
* `δ`: the share (implicit)
* `hζ`, `hp`: these numbers of the metric are positive
* `hω`: so is the discount rate of the robot
* `h0`, `h1`: the share is at least 0 and less than 1
* `hv`: the count at the end is at least 1
* `q`, `hq`: the chances: `(1 − δ)^(1/ζ)` for the left door and `δ^(1/ζ)` for the right one

The result is `OtherWays`. -/
theorem corridor_ways {δ : ℝ} (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ)
    (h1 : δ < 1) (hv : 1 ≤ v)
    (hq : q = fun b => (if b then 1 - δ else δ) ^ (1 / m.ζ)) :
    OtherWays (corridor m univ q v) (corridor m {true} q v) (fun _ _ => 1) δ 0 0 := by
  have g0 : ∀ b : Bool, 0 ≤ if b then 1 - δ else δ := fun b => by
    cases b
    · simpa using h0
    · simpa using h1.le
  have q0 : ∀ b, 0 ≤ q b := fun b => by
    rw [hq]
    exact Real.rpow_nonneg (g0 b) _
  have q1 : ∀ b, q b ^ m.ζ = if b then 1 - δ else δ := fun b => by
    rw [hq]
    show ((if b then 1 - δ else δ) ^ (1 / m.ζ)) ^ m.ζ = _
    rw [← Real.rpow_mul (g0 b), one_div_mul_cancel hζ.ne', Real.rpow_one]
  have hS := corridor_sound (B := univ) hζ hp hω q0 hv
  have f0 := doorFactor_pos (m := m) hp
  exact
    { corridor_world with
      move := fun _ _ _ => rfl
      aims := fun _ _ _ _ _ => rfl
      volumes := fun _ _ y => upto_self le_rfl (volume_nonneg hS () () y)
      ways := fun ix up hM j => by
        have v1 : ∀ s, 0 ≤ (corridor m univ q v).V (fun _ _ => 1) j s := fun s =>
          zero_le_one.trans (one_le_V corridor_ok hS corridor_laws j s)
        obtain ⟨⟨⟩, x⟩ := ix
        have e1 := V_stepOver (p := fun _ _ => 1) corridor_ok hM j
        have e2 := corridor_over (m := m) (B := univ) (v := v) q0
          ((corridor m univ q v).V (fun _ _ => 1) j) x up univ
        have e3 := corridor_over (m := m) (B := univ) (v := v) q0
          ((corridor m univ q v).V (fun _ _ => 1) j) x up {true}
        have e4 := e1.trans e2
        rw [e3, e4]
        simp only [q1, Fintype.sum_bool, sum_singleton, ite_true, Bool.false_eq_true, ite_false]
        have w0 := mul_nonneg f0.le (v1 (⟨(), x - 1⟩ :: up))
        have e5 : 1 + doorFactor m * (1 - δ + δ) *
              (corridor m univ q v).V (fun _ _ => 1) j (⟨(), x - 1⟩ :: up) -
            (1 + doorFactor m * (1 - δ) *
              (corridor m univ q v).V (fun _ _ => 1) j (⟨(), x - 1⟩ :: up)) =
            δ * (doorFactor m * (corridor m univ q v).V (fun _ _ => 1) j (⟨(), x - 1⟩ :: up)) := by
          ring
        rw [e5, abs_of_nonneg (mul_nonneg h0 w0)]
        refine mul_le_mul_of_nonneg_left ?_ h0
        linarith
      edgeV := fun _ _ => upto_self (by simp) (zero_le_one.trans hv)
      edgeVL := fun _ => upto_self (by simp) zero_le_one }

/-- **The bound for missing waypoints is the least one**: for all positive numbers of the metric and
every share `δ < 1`, a bound that depends only on them and on the number `n` of moves left holds if
and only if it is at least `n log₂ (1/(1 − δ))/ζ`.

* `m`: the numbers of the metric (implicit)
* `δ`: the share (implicit)
* `hζ`, `hξ`, `hη`, `hp`, `hω`: these numbers of the metric are positive
* `h0`, `h1`: the share is at least 0 and less than 1
* `E`: a bound for each number of moves left (implicit)

The result is the equivalence. -/
theorem missingBound_iff {δ : ℝ} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    MissingBound m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / m.ζ) ≤ E n := by
  constructor
  · intro h n
    set q : Bool → ℝ := fun b => (if b then 1 - δ else δ) ^ (1 / m.ζ) with hq
    have g0 : ∀ b : Bool, 0 ≤ if b then 1 - δ else δ := fun b => by
      cases b
      · simpa using h0
      · simpa using h1.le
    have q0 : ∀ b, 0 ≤ q b := fun b => Real.rpow_nonneg (g0 b) _
    have q1 : ∀ b, q b ^ m.ζ = if b then 1 - δ else δ := fun b => by
      show ((if b then 1 - δ else δ) ^ (1 / m.ζ)) ^ m.ζ = _
      rw [← Real.rpow_mul (g0 b), one_div_mul_cancel hζ.ne', Real.rpow_one]
    have s1 : ∑ b ∈ (univ : Finset Bool), q b ^ m.ζ = 1 := by
      simp only [q1, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      ring
    have s2 : ∑ b ∈ ({true} : Finset Bool), q b ^ m.ζ = 1 - δ := by
      simp only [q1, sum_singleton, ite_true]
    have a1 := corridor_apart (B := univ) (B' := {true}) hp q0 q0 (by rw [s1]; exact one_pos)
      (by rw [s2]; linarith) n
    rw [s1, s2, div_one, show 1 / m.ζ * -Real.logb 2 (1 - δ) = bitsLost δ / m.ζ by
      rw [bitsLost]; ring] at a1
    refine limit_le a1 fun v hv => ?_
    have a2 := h (corridor m univ q v) (corridor m {true} q v) (fun _ _ => 1) rfl corridor_ok
      corridor_ok (corridor_sound hζ hp hω q0 hv) (corridor_sound hζ hp hω q0 hv) corridor_laws
      (corridor_ways hζ hp hω h0 h1 hv hq) [⟨(), n⟩]
    simpa [corridor] using a2
  · intro h N N' p hm hN hN' hS hS' hp' hw s
    subst hm
    have a1 := (otherWays_fixed hw hN hN' hS hS' hξ hη hp' le_rfl le_rfl h0 h1 s).1 ()
    rw [mul_zero, add_zero, zero_add] at a1
    exact a1.trans (h _)

/-- **The bounds that hold for all pairs of hierarchies in which the misplaced chance alone would
give at most the share `δ`** (in the sense of `OtherChances`), if they depend only on the numbers of
the metric, on `δ` and on the number of moves left.

* `m`: the numbers of the metric
* `δ`: the share
* `E`: a bound in bits for the power of a person, for each number of moves left

The result is a statement about `E`. The pairs are those with one person, one model whose states are
numbers, two own actions and a robot with a single action. -/
def MisplacedBound (m : MetricPar) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ (N N' : OpenHier Unit Bool Unit Unit fun _ => ℕ) (p : Sit Unit (fun _ => ℕ) → Unit → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound → N.Laws p → OtherChances N N' p δ 0 →
      ∀ s, |levelI m.ζ (N.V p () s) - levelI m.ζ (N'.V p () s)| ≤ E (N'.base.rank s)

/-- two corridors with the same doors and different chances.

* `m`, `B`, `q`, `q'`, `v`: the numbers of the corridors (implicit)
* `δ`: the share (implicit)
* `hζ`, `hp`, `hω`: these numbers of the metric are positive
* `h0`: the share is not negative
* `hv`: the count at the end is at least 1
* `hq`: the chances in the first corridor are not negative
* `hD`: the differences of the chances alone would give at most the share `δ` in one hall

The result is `OtherChances`. -/
theorem corridor_chances {δ : ℝ} (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ)
    (hv : 1 ≤ v) (hq : ∀ b, 0 ≤ q b)
    (hD : ∑ b ∈ B, |q b - q' b| ^ m.ζ ≤ δ ^ max m.ζ 1 * ∑ b ∈ B, q b ^ m.ζ) :
    OtherChances (corridor m B q v) (corridor m B q' v) (fun _ _ => 1) δ 0 := by
  have hS := corridor_sound (B := B) hζ hp hω hq hv
  have f0 := doorFactor_pos (m := m) hp
  have d0 : 0 ≤ δ ^ max m.ζ 1 := Real.rpow_nonneg h0 _
  have e0 : 0 ≤ expFactor m.ωH 1 := (Real.exp_pos _).le
  have v1 : ∀ j s, 0 ≤ (corridor m B q v).V (fun _ _ => 1) j s := fun j s =>
    zero_le_one.trans (one_le_V corridor_ok hS corridor_laws j s)
  have l1 : ∀ s, 0 ≤ (corridor m B q v).VL (fun _ _ => 1) s := fun s =>
    (VL_pos corridor_ok hS corridor_laws s).le
  have ap : ∀ μ : Meas ℝ (ℝ × ℕ), misplacedLaw μ μ = 0 := fun μ => by
    rw [misplacedLaw, sub_self, Finsupp.mapRange_zero]
  exact
    { corridor_world with
      unit := rfl
      ways := fun _ _ _ => rfl
      volume := fun _ _ _ => rfl
      aims := fun ix up hM j => by
        obtain ⟨⟨⟩, x⟩ := ix
        have e1 := V_stepOver (p := fun _ _ => 1) corridor_ok hM j
        have e2 := corridor_over (m := m) (B := B) (v := v) hq
          ((corridor m B q v).V (fun _ _ => 1) j) x up B
        have e4 := e1.trans e2
        have w0 := mul_nonneg f0.le (v1 j (⟨(), x - 1⟩ :: up))
        have h1 : ((corridor m B q v).base.model ()).ways j x = B.map ⟨fun b => (some b, x - 1),
          fun _ _ h => Option.some.inj (congrArg Prod.fst h)⟩ := rfl
        rw [e4, h1, sum_map]
        have e5 : ∀ b ∈ B, (((corridor m B q v).base.model ()).wayW j (some b, x - 1) /
              (corridor m B q v).par.p₀) ^ (1 - (corridor m B q v).par.ζ) *
            (corridor m B q v).V (fun _ _ => 1) j (⟨(), x - 1⟩ :: up) *
              |(corridor m B q v).aimAt (fun _ => 1) j ⟨(), x⟩ (some b, x - 1) -
                (corridor m B q' v).aimAt (fun _ => 1) j ⟨(), x⟩ (some b, x - 1)| ^
                  (corridor m B q v).par.ζ =
            doorFactor m * (corridor m B q v).V (fun _ _ => 1) j (⟨(), x - 1⟩ :: up) *
              |q b - q' b| ^ m.ζ := fun b _ => by
          rw [corridor_aim, corridor_aim, corridor_volume, ← sub_mul, abs_mul, abs_of_nonneg e0]
          show (1 / m.p₀) ^ (1 - m.ζ) * _ * (|q b - q' b| * expFactor m.ωH 1) ^ m.ζ = _
          rw [Real.mul_rpow (abs_nonneg _) e0, doorFactor]
          ring
        refine (sum_congr rfl e5).trans_le ?_
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left hD w0).trans ?_
        show _ ≤ δ ^ max m.ζ 1 * _
        have e6 : doorFactor m * (corridor m B q v).V (fun _ _ => 1) j (⟨(), x - 1⟩ :: up) *
              (δ ^ max m.ζ 1 * ∑ b ∈ B, q b ^ m.ζ) = δ ^ max m.ζ 1 *
            (doorFactor m * (∑ b ∈ B, q b ^ m.ζ) *
              (corridor m B q v).V (fun _ _ => 1) j (⟨(), x - 1⟩ :: up)) := by ring
        rw [e6]
        exact mul_le_mul_of_nonneg_left (by linarith) d0
      move := fun ix up hM a ha => by
        have e1 : misplacedLaw (((corridor m B q v).base.model ix.1).moveLawOf ix.2 a)
            (((corridor m B q' v).base.model ix.1).moveLawOf ix.2 a) = 0 := ap _
        rw [e1, Meas.expect_zero]
        exact mul_nonneg h0 (expect_nonneg (hS.move _ _ hM.2 a ha).1 fun k hk =>
          add_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
            (stayExp_nonneg hS.rate (hS.dur _ _ hM.2 a ha k hk)))
              (mul_nonneg (Real.exp_pos _).le (l1 _)))
      after := fun ix up hM a ha => by
        have e1 : misplacedLaw (((corridor m B q v).base.model ix.1).moveLawOf ix.2 a)
            (((corridor m B q' v).base.model ix.1).moveLawOf ix.2 a) = 0 := ap _
        rw [e1, Meas.expect_zero]
        exact mul_nonneg h0 (expect_nonneg (hS.move _ _ hM.2 a ha).1 fun k _ => l1 _)
      edgeV := fun _ _ => upto_self (by simp) (zero_le_one.trans hv)
      edgeVL := fun _ => upto_self (by simp) zero_le_one }

/-- **The bound for misplaced chance is the least one**, too: for all positive numbers of the metric
and every share `δ < 1`, a bound that depends only on them and on the number `n` of moves left holds
if and only if it is at least `n log₂ (1/(1 − δ))/min(ζ, 1)`.

* `m`: the numbers of the metric (implicit)
* `δ`: the share (implicit)
* `hζ`, `hξ`, `hη`, `hp`, `hω`: these numbers of the metric are positive
* `h0`, `h1`: the share is at least 0 and less than 1
* `E`: a bound for each number of moves left (implicit)

The result is the equivalence. -/
theorem misplacedBound_iff {δ : ℝ} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    MisplacedBound m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / min m.ζ 1) ≤ E n := by
  constructor
  · intro h n
    have d1 : 0 < 1 - δ := by linarith
    rcases le_total 1 m.ζ with z1 | z1
    · set q : Bool → ℝ := fun _ => 1 with hq
      set q' : Bool → ℝ := fun _ => 1 - δ with hq'
      have s1 : ∑ b ∈ ({true} : Finset Bool), q b ^ m.ζ = 1 := by simp [hq]
      have s2 : ∑ b ∈ ({true} : Finset Bool), q' b ^ m.ζ = (1 - δ) ^ m.ζ := by simp [hq']
      have a1 := corridor_apart (m := m) (B := {true}) (B' := {true}) hp
        (fun _ => zero_le_one) (fun _ => d1.le) (by rw [s1]; exact one_pos)
        (by rw [s2]; exact Real.rpow_pos_of_pos d1 _) n
      rw [s1, s2, div_one, Real.logb_rpow_eq_mul_logb_of_pos d1, show 1 / m.ζ *
        -(m.ζ * Real.logb 2 (1 - δ)) = bitsLost δ / min m.ζ 1 by
          rw [bitsLost, min_eq_right z1]; field_simp] at a1
      refine limit_le a1 fun v hv => ?_
      have a2 := h (corridor m {true} q v) (corridor m {true} q' v) (fun _ _ => 1) rfl corridor_ok
        corridor_ok (corridor_sound hζ hp hω (fun _ => zero_le_one) hv)
        (corridor_sound hζ hp hω (fun _ => d1.le) hv) corridor_laws
        (corridor_chances hζ hp hω h0 hv (fun _ => zero_le_one) (by
          simp [hq, hq', max_eq_left z1, abs_of_nonneg h0])) [⟨(), n⟩]
      simpa [corridor] using a2
    · set q : Bool → ℝ := fun b => (if b then 1 - δ else δ) ^ (1 / m.ζ) with hq
      set q' : Bool → ℝ := fun b => if b then (1 - δ) ^ (1 / m.ζ) else 0 with hq'
      have g0 : ∀ b : Bool, 0 ≤ if b then 1 - δ else δ := fun b => by
        cases b
        · simpa using h0
        · simpa using h1.le
      have q0 : ∀ b, 0 ≤ q b := fun b => Real.rpow_nonneg (g0 b) _
      have q0' : ∀ b, 0 ≤ q' b := fun b => by
        cases b
        · simp [hq']
        · simpa [hq'] using Real.rpow_nonneg d1.le (1 / m.ζ)
      have r1 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / m.ζ)) ^ m.ζ = x := fun x hx => by
        rw [← Real.rpow_mul hx, one_div_mul_cancel hζ.ne', Real.rpow_one]
      have s1 : ∑ b ∈ (univ : Finset Bool), q b ^ m.ζ = 1 := by
        simp only [hq, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, r1 _ d1.le,
          r1 _ h0]
        ring
      have s2 : ∑ b ∈ (univ : Finset Bool), q' b ^ m.ζ = 1 - δ := by
        simp only [hq', Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, r1 _ d1.le,
          Real.zero_rpow hζ.ne', add_zero]
      have s3 : ∑ b ∈ (univ : Finset Bool), |q b - q' b| ^ m.ζ = δ := by
        simp only [hq, hq', Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sub_self,
          abs_zero, Real.zero_rpow hζ.ne', sub_zero, zero_add,
          abs_of_nonneg (Real.rpow_nonneg h0 (1 / m.ζ)), r1 _ h0]
      have a1 := corridor_apart (B := univ) (B' := univ) hp q0 q0' (by rw [s1]; exact one_pos)
        (by rw [s2]; exact d1) n
      rw [s1, s2, div_one, show 1 / m.ζ * -Real.logb 2 (1 - δ) = bitsLost δ / min m.ζ 1 by
        rw [bitsLost, min_eq_left z1]; ring] at a1
      refine limit_le a1 fun v hv => ?_
      have a2 := h (corridor m univ q v) (corridor m univ q' v) (fun _ _ => 1) rfl corridor_ok
        corridor_ok (corridor_sound hζ hp hω q0 hv) (corridor_sound hζ hp hω q0' hv) corridor_laws
        (corridor_chances hζ hp hω h0 hv q0 (by
          rw [s1, s3, max_eq_right z1, Real.rpow_one, mul_one])) [⟨(), n⟩]
      simpa [corridor] using a2
  · intro h N N' p hm hN hN' hS hS' hp' hw s
    subst hm
    have a1 := (otherChances_fixed hw hN hN' hS hS' hξ hη hp' le_rfl h0 h1 s).1 ()
    rw [zero_add] at a1
    exact a1.trans (h _)

end SafeAgents.Rough
