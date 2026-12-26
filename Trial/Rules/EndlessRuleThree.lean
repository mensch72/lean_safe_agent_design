import Trial.Rules.EndlessRoom
import Trial.Rules.EndlessRuleOne

/-!
# Where situations recur: for every `β > η` there may be three consistent policies (trial)

`Trial/Rules/EndlessRuleOne.lean` proves that exactly one policy is consistent with the note's rule
if `β ≤ η`, if all moves from a situation take the same time, and if the robot has no hand in what
the humans can reach. This file shows that the first condition cannot be weakened: for all numbers
of the metric with `β > η` there are data that meet the two other conditions, and three consistent
policies (`three_of_lt`).

The example is the room that the robot may leave (`Trial/Rules/EndlessRoom.lean`), without
waypoints, so that the humans' power in the room is 0. Let `u` be the value of `V_L` in the room
divided by the one outside, and `b = β/η`. The robot stays with chance `1/(1 + u^b)`, and the
recursion reads

  `u = c + δ (u + u^b)/(1 + u^b)`,

where `δ` is the discount of a move, and `c > 0` may be chosen through the value outside. The
fraction, divided by `u`, is near 1 for small `u`; for `b > 1` and `u = 1/2` it is greater. So for
suitable `δ` and `c` the right side minus `u` is positive, negative, positive and negative at four
growing points (`three_points`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier.EndlessThree

open Hierarchy Constrained EndlessRoom Filter Topology

/-- **The equation with three solutions.**

* `b`, `hb`: an exponent above 1

The result is a discount `δ`, a number `c`, and three positive solutions of
`u = c + δ (u + u^b)/(1 + u^b)`. -/
theorem three_points {b : ℝ} (hb : 1 < b) : ∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧
    ∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ x = c + δ * ((x + x ^ b) / (1 + x ^ b)) ∧
      y = c + δ * ((y + y ^ b) / (1 + y ^ b)) ∧ z = c + δ * ((z + z ^ b) / (1 + z ^ b)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  -- the fraction, divided by `u`
  let r : ℝ → ℝ := fun u => (1 + u ^ (b - 1)) / (1 + u ^ b)
  have hr : ∀ u : ℝ, 0 < u → (u + u ^ b) / (1 + u ^ b) = u * r u := fun u hu => by
    have e : u ^ b = u * u ^ (b - 1) := by
      rw [show b = 1 + (b - 1) by ring, Real.rpow_add hu, Real.rpow_one]
      ring_nf
    show _ = u * ((1 + u ^ (b - 1)) / (1 + u ^ b))
    rw [← mul_div_assoc, mul_add, mul_one, ← e]
  -- it is above 1 at 1/2
  have q0 : (0 : ℝ) < (1 / 2) ^ b := Real.rpow_pos_of_pos (by norm_num) _
  have q1 : ((1 : ℝ) / 2) ^ (b - 1) = 2 * (1 / 2) ^ b := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    ring
  have r2 : r (1 / 2) = 1 + (1 / 2) ^ b / (1 + (1 / 2) ^ b) := by
    show (1 + ((1 : ℝ) / 2) ^ (b - 1)) / (1 + (1 / 2) ^ b) = _
    rw [q1]
    field_simp
    ring
  -- a point where it is smaller
  obtain ⟨u₁, hu₁, h1, h1'⟩ : ∃ u : ℝ, 0 < u ∧ u < 1 / 2 ∧
      u ^ (b - 1) < (1 / 2) ^ b / (1 + (1 / 2) ^ b) := by
    have t : Tendsto (fun u : ℝ => u ^ (b - 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) (b - 1) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have e1 := t.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ b / (1 + (1 / 2) ^ b) by positivity)
    have e2 : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨u, h, h'⟩ := (e1.and e2).exists
    exact ⟨u, h'.1, h'.2, h⟩
  have p1 : 0 < u₁ ^ b := Real.rpow_pos_of_pos hu₁ _
  have r1 : 1 < r u₁ := by
    show 1 < (1 + u₁ ^ (b - 1)) / (1 + u₁ ^ b)
    rw [one_lt_div (by positivity)]
    linarith [Real.rpow_lt_rpow_of_exponent_gt hu₁ (by linarith) (show b - 1 < b by linarith)]
  have r12 : r u₁ < r (1 / 2) := by
    rw [r2]
    show (1 + u₁ ^ (b - 1)) / (1 + u₁ ^ b) < _
    refine (div_le_self (by positivity) (by linarith)).trans_lt ?_
    linarith
  -- the discount
  obtain ⟨δ, d1, d2⟩ := exists_between (one_div_lt_one_div_of_lt (zero_lt_one.trans r1) r12)
  have r0 : 0 < r (1 / 2) := (zero_lt_one.trans r1).trans r12
  have hδ : 0 < δ := (one_div_pos.2 r0).trans d1
  have d1' : 1 < δ * r (1 / 2) := (div_lt_iff₀ r0).1 d1
  have d2' : δ * r u₁ < 1 := (lt_div_iff₀ (zero_lt_one.trans r1)).1 d2
  have hδ1 : δ < 1 := by nlinarith
  -- the number that a move adds
  let c : ℝ := u₁ * (1 - δ * r u₁) / 2
  have hc : 0 < c := div_pos (mul_pos hu₁ (sub_pos.2 d2')) two_pos
  let h : ℝ → ℝ := fun u => c + δ * ((u + u ^ b) / (1 + u ^ b)) - u
  have hcont : ContinuousOn h (Set.Ici 0) := by
    have c1 : Continuous fun u : ℝ => u ^ b := Real.continuous_rpow_const hb0.le
    refine (continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_id.add c1.continuousOn).div (continuousOn_const.add c1.continuousOn)
        fun u hu => ?_))).sub continuousOn_id
    exact (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hu b)).ne'
  have h0 : 0 < h c := by
    have : 0 < c ^ b := Real.rpow_pos_of_pos hc _
    show 0 < c + δ * ((c + c ^ b) / (1 + c ^ b)) - c
    have : 0 < δ * ((c + c ^ b) / (1 + c ^ b)) := by positivity
    linarith
  have hh1 : h u₁ < 0 := by
    show u₁ * (1 - δ * r u₁) / 2 + δ * ((u₁ + u₁ ^ b) / (1 + u₁ ^ b)) - u₁ < 0
    rw [hr u₁ hu₁]
    nlinarith [mul_pos hu₁ (sub_pos.2 d2')]
  have hh2 : 0 < h (1 / 2) := by
    show 0 < c + δ * ((1 / 2 + (1 / 2) ^ b) / (1 + (1 / 2) ^ b)) - 1 / 2
    rw [hr (1 / 2) (by norm_num)]
    nlinarith
  have hu₃ : 1 < c / (1 - δ) + 1 := by
    have : 0 < c / (1 - δ) := div_pos hc (by linarith)
    linarith
  have hh3 : h (c / (1 - δ) + 1) < 0 := by
    generalize hu : c / (1 - δ) + 1 = u at hu₃
    have e : c = (1 - δ) * (u - 1) := by
      rw [← hu, add_sub_cancel_right, mul_div_cancel₀]
      linarith
    have p : 0 < u ^ b := Real.rpow_pos_of_pos (by linarith) _
    have g : (u + u ^ b) / (1 + u ^ b) ≤ u := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    show c + δ * ((u + u ^ b) / (1 + u ^ b)) - u < 0
    nlinarith [mul_le_mul_of_nonneg_left g hδ.le]
  have hcu : c < u₁ := by
    show u₁ * (1 - δ * r u₁) / 2 < u₁
    nlinarith [mul_pos hu₁ (mul_pos hδ (zero_lt_one.trans r1))]
  -- three zeros
  obtain ⟨x, ⟨x1, x2⟩, x3⟩ := intermediate_value_Icc' hcu.le
    (hcont.mono fun u hu => hc.le.trans hu.1) ⟨hh1.le, h0.le⟩
  obtain ⟨y, ⟨y1, y2⟩, y3⟩ := intermediate_value_Icc h1.le
    (hcont.mono fun u hu => hu₁.le.trans hu.1) ⟨hh1.le, hh2.le⟩
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := intermediate_value_Icc'
    (show (1 : ℝ) / 2 ≤ c / (1 - δ) + 1 by linarith)
    (hcont.mono fun u hu => (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans hu.1) ⟨hh3.le, hh2.le⟩
  have x4 : x ≠ u₁ := fun e => hh1.ne (e ▸ x3)
  have y4 : y ≠ u₁ := fun e => hh1.ne (e ▸ y3)
  have y5 : y ≠ 1 / 2 := fun e => hh2.ne' (e ▸ y3)
  exact ⟨δ, c, hδ, hδ1, hc, x, y, z, hc.trans_le x1, (lt_of_le_of_ne x2 x4).trans_le y1,
    (lt_of_le_of_ne y2 y5).trans_le z1, (sub_eq_zero.1 x3).symm, (sub_eq_zero.1 y3).symm,
    (sub_eq_zero.1 z3).symm⟩

/-- **A solution of the equation gives a consistent policy.**

* `m`, `hx`: the numbers of the metric, with `ξ ≠ 0`
* `d`, `v`, `hv`: the time of the moves, and the value of `V_L` outside, which is positive
* `c`, `hc`: the number that a move adds, divided by the value outside
* `u`, `hu`, `h`: a positive solution of the equation

The result is that the rule for the value `v u` in the room is consistent, and the chance of
staying. -/
theorem steady_of_root {m : MetricPar} (hx : m.ξ ≠ 0) {d v c : ℝ} (hv : 0 < v)
    (hc : stayExp m.ωr d = v * c) {u : ℝ} (hu : 0 < u)
    (h : u = c + expFactor m.ωr d * ((u + u ^ (m.β / m.η)) / (1 + u ^ (m.β / m.η)))) :
    (roomData m d ∅ (fun _ => 0) 1 v).Steady places
        ((roomData m d ∅ (fun _ => 0) 1 v).ruleOf (vals v (v * u))) (fun _ => vals 1 1)
        (vals v (v * u)) ∧
      (roomData m d ∅ (fun _ => 0) 1 v).ruleOf (vals v (v * u)) home true =
        1 / (1 + u ^ (m.β / m.η)) := by
  have hw : 0 < v * u := mul_pos hv hu
  have hs : 0 < u ^ (m.β / m.η) := Real.rpow_pos_of_pos hu _
  have hA : 0 < v ^ (-(m.β / m.η)) := Real.rpow_pos_of_pos hv _
  have e : (v * u) ^ (-(m.β / m.η)) = v ^ (-(m.β / m.η)) * (u ^ (m.β / m.η))⁻¹ := by
    rw [Real.mul_rpow hv.le hu.le, Real.rpow_neg hu.le]
  have r1 : (roomData m d ∅ (fun _ => 0) 1 v).ruleOf (vals v (v * u)) home true =
      1 / (1 + u ^ (m.β / m.η)) := by
    refine (rule_home (W := vals v (v * u)) hw hv true).trans ?_
    show (v * u) ^ (-(m.β / m.η)) / ((v * u) ^ (-(m.β / m.η)) + v ^ (-(m.β / m.η))) = _
    rw [e]
    field_simp
  have r2 : (roomData m d ∅ (fun _ => 0) 1 v).ruleOf (vals v (v * u)) home false =
      u ^ (m.β / m.η) / (1 + u ^ (m.β / m.η)) := by
    refine (rule_home (W := vals v (v * u)) hw hv false).trans ?_
    show v ^ (-(m.β / m.η)) / ((v * u) ^ (-(m.β / m.η)) + v ^ (-(m.β / m.η))) = _
    rw [e]
    field_simp
  refine ⟨steady_mk le_rfl hv le_rfl hw (add_eq_left.2 Finset.sum_empty).symm ?_ fun a => rfl, r1⟩
  unfold lowStepRoom
  rw [powerOf_eq hx, r1, r2, hc]
  show v * u = _ * ((2 : ℝ) ^ (-(m.η * (1 / m.ζ * Real.logb 2 1))) * (v * c) + _) +
    _ * ((2 : ℝ) ^ (-(m.η * (1 / m.ζ * Real.logb 2 1))) * (v * c) + _)
  rw [Real.logb_one, mul_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul]
  generalize u ^ (m.β / m.η) = s at *
  generalize expFactor m.ωr d = δ at *
  have e2 : v * u = v * (c + δ * ((u + s) / (1 + s))) := congrArg (v * ·) h
  refine e2.trans ?_
  field_simp
  ring

/-- **For all numbers with `β > η` there may be three consistent policies**, although all moves take
the same time and the robot has no hand in what the human can reach.

* `m`: the numbers of the metric
* `hp`, `hz`, `hx`, `hη`, `hr`: the unit is not negative, `ζ > 0`, `ξ ≠ 0`, `η > 0`, and the robot's
  rate is positive
* `hβ`: `β` is greater than `η`

The result is a time `d` of the moves and a value `v` of `V_L` outside the room, for which the
data meet all conditions of `steady_exactly_one` but `β ≤ η`, and three consistent policies with
different chances of staying in the room. -/
theorem three_of_lt {m : MetricPar} (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hx : m.ξ ≠ 0) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hβ : m.η < m.β) : ∃ d v : ℝ,
    (roomData m d ∅ (fun _ => 0) 1 v).Sound ∧ (roomData m d ∅ (fun _ => 0) 1 v).SameTime places ∧
      (roomData m d ∅ (fun _ => 0) 1 v).NoHand places ∧
        ∃ p₁ p₂ p₃ V W₁ W₂ W₃, (roomData m d ∅ (fun _ => 0) 1 v).Steady places p₁ V W₁ ∧
          (roomData m d ∅ (fun _ => 0) 1 v).Steady places p₂ V W₂ ∧
            (roomData m d ∅ (fun _ => 0) 1 v).Steady places p₃ V W₃ ∧
              p₁ home true < p₂ home true ∧ p₂ home true < p₃ home true := by
  have hb : 1 < m.β / m.η := (one_lt_div hη).2 hβ
  obtain ⟨δ, c, h0, h1, hc, x, y, z, hx0, hxy, hyz, ex, ey, ez⟩ := three_points hb
  have hd : expFactor m.ωr (-Real.log δ / m.ωr) = δ := by
    unfold expFactor
    rw [mul_div_cancel₀ _ hr.ne', neg_neg, Real.exp_log h0]
  have hv : 0 < (1 - δ) / m.ωr / c := div_pos (div_pos (sub_pos.2 h1) hr) hc
  have hk : stayExp m.ωr (-Real.log δ / m.ωr) = (1 - δ) / m.ωr / c * c := by
    rw [div_mul_cancel₀ _ hc.ne', stayExp, hd]
  have hd0 : 0 < -Real.log δ / m.ωr := div_pos (neg_pos.2 (Real.log_neg h0 h1)) hr
  have hy0 := hx0.trans hxy
  rw [← hd] at ex ey ez
  obtain ⟨s1, t1⟩ := steady_of_root hx hv hk (hy0.trans hyz) ez
  obtain ⟨s2, t2⟩ := steady_of_root hx hv hk hy0 ey
  obtain ⟨s3, t3⟩ := steady_of_root hx hv hk hx0 ex
  have lt : ∀ {u w : ℝ}, 0 < u → u < w →
      1 / (1 + w ^ (m.β / m.η)) < 1 / (1 + u ^ (m.β / m.η)) := fun {u w} hu huw =>
    one_div_lt_one_div_of_lt (add_pos zero_lt_one (Real.rpow_pos_of_pos hu _))
      (add_lt_add_right (Real.rpow_lt_rpow hu.le huw (zero_lt_one.trans hb)) 1)
  refine ⟨-Real.log δ / m.ωr, (1 - δ) / m.ωr / c,
    sound hp hz hr hd0.le (fun _ _ => le_rfl) le_rfl hv, fun ix up hs hm => ?_,
    fun ix up hs hm _ y hy => ?_, _, _, _, _, _, _, _, s1, s2, s3, ?_, ?_⟩
  · cases eq_home hs hm
    exact ⟨_, hd0, fun a _ m' hm' => by
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      rfl⟩
  · cases eq_home hs hm
    exact absurd hy (Finset.notMem_empty _)
  · rw [t1, t2]
    exact lt hy0 hyz
  · rw [t2, t3]
    exact lt hx0 hxy

end SafeAgents.OpenHier.EndlessThree
