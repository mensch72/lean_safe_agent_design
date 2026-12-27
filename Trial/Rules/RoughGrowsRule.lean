import Trial.Rules.RoughGrowsWorld

/-!
# What the metric and the soft rule give in the example

For the world of `RoughGrowsWorld.lean`: two versions of it that differ only in the values at the
end (`branching_near`), and the formulas of the metric for a robot that follows the soft rule.

* `powerAt`: the power of the person at a place. The power of all, `P`, is the same number, because
  there is one person (`powerAt_eq`).
* `longAt`: the long-term level at a place.
* `chance_true`: the robot helps with the chance `firstChance β y z`, where `y` and `z` are the
  long-term levels after help and after turning away.
* `powerAt_move`: the power at a place from the power at the next place and from the chance of help.
  In bits, the chance is added to the next power.
* `longAt_move`: the long-term level from the present power and the two later levels.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained OpenHier Filter Topology

variable {m : MetricPar} {e e' : Place → ℝ} {p : Sit Unit PlaceSt → Bool → ℝ} {ε₀ : ℝ}

/-- **the example with two lists of values at the end.** If the values differ by at most `ε₀` bits,
the two hierarchies are the same up to this error at the edge. All chances are the same.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `e'`: other values at the end (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `hζ`: `0 ≤ m.ζ`
* `hη`: `0 ≤ m.η`
* `h0`: `0 ≤ ε₀`
* `h`: `∀ (x : Place), |e x - e' x| ≤ ε₀`

The result: the condition `Near` with the errors 0 and `ε₀`. -/
theorem branching_near (hζ : 0 ≤ m.ζ) (hη : 0 ≤ m.η) (h0 : 0 ≤ ε₀) (h : ∀ x, |e x - e' x| ≤ ε₀) :
    Near (branching m e) (branching m e') 0 ε₀ := by
  have key : ∀ x : ℝ, Upto 0 x x := fun x => ⟨by simp, by simp⟩
  refine ⟨rfl, rfl, fun s => Iff.rfl, fun s μ μ' h1 h2 a => ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => key _, fun _ _ _ _ _ _ _ _ _ => key _,
    fun _ _ _ _ _ _ _ => key _, fun _ s => ?_, fun s => ?_⟩
  · obtain rfl : μ = μ' := Option.some.inj (h1.symm.trans h2)
    rw [mul_zero]
    exact key _
  · match s with
    | [] => exact upto_self (mul_nonneg hζ h0) zero_le_one
    | ix :: _ =>
      refine upto_two_rpow ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hζ]
      exact mul_le_mul_of_nonneg_left (h _) hζ
  · match s with
    | [] => exact upto_self (mul_nonneg (add_nonneg zero_le_one hη) h0) zero_le_one
    | ix :: _ =>
      refine upto_two_rpow ?_
      rw [show -(m.η * e ix.2) - -(m.η * e' ix.2) = -(m.η * (e ix.2 - e' ix.2)) by ring, abs_neg,
        abs_mul, abs_of_nonneg hη]
      exact (mul_le_mul_of_nonneg_left (h _) hη).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h0)

/-- **the long-term level at the edge has the same error**: at most `ε₀` bits.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `e'`: other values at the end (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `hη`: `0 ≤ m.η`
* `h`: `∀ (x : Place), |e x - e' x| ≤ ε₀`
* `h0`: `0 ≤ ε₀`
* `s`: the situation

The result: the values `V_L` at the edge are right up to `2^(η ε₀)`. -/
theorem branching_edge (hη : 0 ≤ m.η) (h : ∀ x, |e x - e' x| ≤ ε₀) (h0 : 0 ≤ ε₀)
    (s : Sit Unit PlaceSt) :
    Upto (m.η * ε₀) ((branching m e).edgeVL s) ((branching m e').edgeVL s) := by
  match s with
  | [] => exact upto_self (mul_nonneg hη h0) zero_le_one
  | ix :: _ =>
    refine upto_two_rpow ?_
    rw [show -(m.η * e ix.2) - -(m.η * e' ix.2) = -(m.η * (e ix.2 - e' ix.2)) by ring, abs_neg,
      abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (h _) hη

/-- the person has one waypoint: the next place on the same side.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `x`: the place

The result is the equation. -/
theorem ways_eq (x : Place) :
    ((branching m e).base.model ()).ways () x = {(none, x.next true)} := rfl

/-- its volume is 1.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `y`: the place of the waypoint

The result is the equation. -/
theorem wayW_eq (y : Place) : ((branching m e).base.model ()).wayW () (none, y) = 1 := by
  simp [WayModel.wayW, branching]

/-- the robot always has both actions.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `x`: the place

The result is the equation. -/
theorem menu_eq (x : Place) :
    ((branching m e).base.model ()).robotMenu x = (Finset.univ : Finset Bool) := rfl

/-- each action surely takes the time 1 and leads to its next place.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `x`: the place
* `a`: the action of the robot: `true` helps, `false` turns away

The result is the equation. -/
theorem law_eq (x : Place) (a : Bool) :
    ((branching m e).base.model ()).moveLawOf x a = Meas.pure ((1 : ℝ), x.next a) := rfl

/-- if the robot helps, the person surely gets to the waypoint, in the time 1.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `x`: the place
* `y`: a waypoint

The result is the equation. -/
theorem aim_true (x : Place) (y : Option Unit × Place) :
    (branching m e).aimOf () () x y true = Meas.pure (1 : ℝ) := rfl

/-- if the robot turns away, the person has no chance to get there.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `x`: the place
* `y`: a waypoint

The result is the equation. -/
theorem aim_false (x : Place) (y : Option Unit × Place) :
    (branching m e).aimOf () () x y false = 0 := rfl

/-- the value `V` at a place with moves left.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `p`: the policy of the robot (implicit)
* `x`: the place (implicit)
* `hx`: `x.left ≠ 0`

The result is the equation. -/
theorem V_sit {x : Place} (hx : x.left ≠ 0) : (branching m e).V p () (sit x) =
    1 + termReal m.ζ (1 / m.p₀) (p (sit x) true * expFactor m.ωH 1) *
      (branching m e).V p () (sit (x.next true)) := by
  rw [sit, V_move branching_ok p () (sit_hand x) (by simp [branching, hx]), ways_eq,
    Finset.sum_singleton, wayW_eq, menu_eq, Fintype.sum_bool, aim_true, aim_false,
    Meas.expect_pure, Meas.expect_zero, mul_zero, add_zero]
  rfl

/-- the value `V_L` at a place with moves left.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `p`: the policy of the robot (implicit)
* `x`: the place (implicit)
* `hx`: `x.left ≠ 0`

The result is the equation. -/
theorem VL_sit {x : Place} (hx : x.left ≠ 0) : (branching m e).VL p (sit x) =
    p (sit x) true * ((2 : ℝ) ^ (-(m.η * (branching m e).P p (sit x))) * stayExp m.ωr 1 +
        expFactor m.ωr 1 * (branching m e).VL p (sit (x.next true))) +
      p (sit x) false * ((2 : ℝ) ^ (-(m.η * (branching m e).P p (sit x))) * stayExp m.ωr 1 +
        expFactor m.ωr 1 * (branching m e).VL p (sit (x.next false))) := by
  rw [sit, VL_move branching_ok p (sit_hand x) (by simp [branching, hx]), menu_eq,
    Fintype.sum_bool, law_eq, law_eq, Meas.expect_pure, Meas.expect_pure]
  rfl

/-- **the power of the person at a place**, in bits.

* `m`: the numbers of the metric
* `e`: the values at the end, in bits, for each place
* `p`: the policy of the robot
* `x`: the place

The result is a number. -/
noncomputable def powerAt (m : MetricPar) (e : Place → ℝ) (p : Sit Unit PlaceSt → Bool → ℝ)
    (x : Place) : ℝ := levelI m.ζ ((branching m e).V p () (sit x))

/-- **the long-term level at a place**, in bits.

* `m`: the numbers of the metric
* `e`: the values at the end, in bits, for each place
* `p`: the policy of the robot
* `x`: the place

The result is a number. -/
noncomputable def longAt (m : MetricPar) (e : Place → ℝ) (p : Sit Unit PlaceSt → Bool → ℝ)
    (x : Place) : ℝ := (branching m e).L p (sit x)

/-- the power of all is the power of the only person.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `p`: the policy of the robot (implicit)
* `hξ`: `m.ξ ≠ 0`
* `x`: the place

The result is the equation. -/
theorem powerAt_eq (hξ : m.ξ ≠ 0) (x : Place) :
    (branching m e).P p (sit x) = powerAt m e p x := by
  show levelP m.ξ (fun _ : Unit => (1 : ℝ)) (fun _ => powerAt m e p x) = _
  rw [levelP, Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- at the end the power is the given value.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `p`: the policy of the robot (implicit)
* `hζ`: `m.ζ ≠ 0`
* `x`: the place (implicit)
* `hx`: `x.left = 0`

The result is the equation. -/
theorem powerAt_edge (hζ : m.ζ ≠ 0) {x : Place} (hx : x.left = 0) : powerAt m e p x = e x := by
  rw [powerAt, V_edge p () (sit_hand x) (by simp [atEdge, branching, sit, hx])]
  show 1 / m.ζ * Real.logb 2 ((2 : ℝ) ^ (m.ζ * e x)) = _
  rw [Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- at the end the long-term level is the given value, too.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `p`: the policy of the robot (implicit)
* `hη`: `m.η ≠ 0`
* `x`: the place (implicit)
* `hx`: `x.left = 0`

The result is the equation. -/
theorem longAt_edge (hη : m.η ≠ 0) {x : Place} (hx : x.left = 0) : longAt m e p x = e x := by
  show levelL m.η ((branching m e).VL p (sit x)) = _
  rw [VL_edge p (sit_hand x) (by simp [atEdge, branching, sit, hx])]
  show -(1 / m.η) * Real.logb 2 ((2 : ℝ) ^ (-(m.η * e x))) = _
  rw [Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- the chances of the two actions, for a robot that follows the soft rule.

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `p`: the policy of the robot (implicit)
* `hc`: `(branching m e).Consistent p`
* `x`: the place (implicit)
* `hx`: `x.left ≠ 0`

The result is the two equations. -/
theorem chance_true (hc : (branching m e).Consistent p) {x : Place} (hx : x.left ≠ 0) :
    p (sit x) true = firstChance m.β (longAt m e p (x.next true)) (longAt m e p (x.next false)) ∧
      p (sit x) false = 1 - p (sit x) true := by
  have h1 : ∀ a, p (sit x) a =
      softRule (Finset.univ : Finset Bool) m.β (fun a => longAt m e p (x.next a)) a := fun a => by
    have h2 := hc (sit x) (sit_moves hx) a
    have h3 : ∀ a, (branching m e).Q p (sit x) a = longAt m e p (x.next a) := fun a => by
      rw [sit, Q_eq branching_ok]
      show levelL m.η (Meas.expect (Meas.pure ((1 : ℝ), x.next a)) _) = _
      rw [Meas.expect_pure]
      rfl
    rw [h2, ← funext h3]
    rfl
  have a1 : (0 : ℝ) < 2 ^ (m.β * longAt m e p (x.next true)) := Real.rpow_pos_of_pos two_pos _
  have a2 : (0 : ℝ) < 2 ^ (m.β * longAt m e p (x.next false)) := Real.rpow_pos_of_pos two_pos _
  have h4 := h1 true
  have h5 := h1 false
  simp only [softRule, Finset.mem_univ, ite_true, Fintype.sum_bool] at h4 h5
  refine ⟨h4, ?_⟩
  rw [h4, h5]
  field_simp
  ring

/-- the factor that every move brings into the value `V`, apart from the chance of help.

* `m`: the numbers of the metric

The result is a number. -/
noncomputable def pathFactor (m : MetricPar) : ℝ :=
  (1 / m.p₀) ^ (1 - m.ζ) * expFactor m.ωH 1 ^ m.ζ

/-- **the power before a move, from the power after help and the chance of help.**

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `p`: the policy of the robot (implicit)
* `hζ`: `0 < m.ζ`
* `hp`: `0 < m.p₀`
* `hω`: `0 < m.ωr`
* `he`: `∀ (x : Place), 0 ≤ e x`
* `hc`: `(branching m e).Consistent p`
* `x`: the place (implicit)
* `hx`: `x.left ≠ 0`

The result is the equation. -/
theorem powerAt_move (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (he : ∀ x, 0 ≤ e x)
    (hc : (branching m e).Consistent p) {x : Place} (hx : x.left ≠ 0) :
    powerAt m e p x = levelI m.ζ (1 + pathFactor m * (2 : ℝ) ^ (m.ζ *
      (powerAt m e p (x.next true) + Real.logb 2 (p (sit x) true)))) := by
  have h1 : 0 < p (sit x) true := by
    rw [(chance_true hc hx).1]
    exact (firstChance_mem _ _ _).1
  have hV : 0 < (branching m e).V p () (sit (x.next true)) := by
    have hS := branching_sound (m := m) (e := e) hζ hp hω he
    exact zero_lt_one.trans_le (one_le_V branching_ok hS (consistent_laws branching_ok hc) _ _)
  have h2 : (2 : ℝ) ^ (m.ζ * powerAt m e p (x.next true)) =
      (branching m e).V p () (sit (x.next true)) := two_rpow_levelI hζ.ne' hV
  have h3 : (2 : ℝ) ^ (m.ζ * Real.logb 2 (p (sit x) true)) = p (sit x) true ^ m.ζ := by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) h1]
  have hE : 0 < expFactor m.ωH 1 := Real.exp_pos _
  rw [mul_add, Real.rpow_add two_pos, h2, h3, powerAt]
  rw [V_sit hx, termReal, pathFactor, Real.mul_rpow h1.le hE.le]
  ring_nf

/-- **the long-term level before a move, from the present power and the later levels.**

* `m`: the numbers of the metric (implicit)
* `e`: the values at the end, in bits, for each place (implicit)
* `p`: the policy of the robot (implicit)
* `hζ`: `0 < m.ζ`
* `hξ`: `0 < m.ξ`
* `hη`: `0 < m.η`
* `hp`: `0 < m.p₀`
* `hω`: `0 < m.ωr`
* `he`: `∀ (x : Place), 0 ≤ e x`
* `hc`: `(branching m e).Consistent p`
* `x`: the place (implicit)
* `hx`: `x.left ≠ 0`

The result is the equation. -/
theorem longAt_move (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (he : ∀ x, 0 ≤ e x) (hc : (branching m e).Consistent p) {x : Place} (hx : x.left ≠ 0) :
    longAt m e p x = levelL m.η ((2 : ℝ) ^ (-(m.η * powerAt m e p x)) * stayExp m.ωr 1 +
      expFactor m.ωr 1 * (p (sit x) true * (2 : ℝ) ^ (-(m.η * longAt m e p (x.next true))) +
        (1 - p (sit x) true) * (2 : ℝ) ^ (-(m.η * longAt m e p (x.next false))))) := by
  have hS := branching_sound (m := m) (e := e) hζ hp hω he
  have hW : ∀ a, (2 : ℝ) ^ (-(m.η * longAt m e p (x.next a))) =
      (branching m e).VL p (sit (x.next a)) := fun a =>
    two_rpow_neg_levelL hη.ne' (VL_pos branching_ok hS (consistent_laws branching_ok hc) _)
  rw [hW, hW, ← (chance_true hc hx).2, ← powerAt_eq hξ.ne' x]
  show levelL m.η ((branching m e).VL p (sit x)) = _
  have h1 := (chance_true hc hx).2
  refine congrArg (levelL m.η) ((VL_sit hx).trans ?_)
  linear_combination ((2 : ℝ) ^ (-(m.η * (branching m e).P p (sit x))) * stayExp m.ωr 1) * h1

end SafeAgents.Rough
