import Trial.Power.OwnReference.ParGeneralOwnHomotopy

/-!
# Large-scale limits in the explicit own-reference jump family

Every own-reference branch of `jumpFamily`, without any continuity or uniqueness
assumption, converges to `-4` as the common strength scale tends to infinity.
The corresponding probability of `true` converges to one.  The proofs use only
the uniform reference bounds and a squeeze between `sigmoid t` and one.
-/

namespace SafeAgents.Constrained.ParJumpLimits

open Set Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParGeneralOwnHomotopy

/-- At a nonnegative scale, every own reference in the jump family has the
explicit sigmoid equation. -/
theorem jump_own_eq_sigmoid {t r : ℝ} (ht : 0 ≤ t)
    (h : own (jumpFamily t) jumpPoint r) :
    r = 8 * Real.sigmoid (r + 8 + t) - 12 := by
  have hb := jump_own_bounds ht h
  have hr0 : r ≤ 0 := by linarith [hb.2]
  have hlaw := jump_law_true (t := t) (r := r) hb.1 hr0
  change 8 * (jumpFamily t).law jumpPoint r true - 12 = r at h
  rw [hlaw] at h
  linarith

/-- A uniform lower bound for every own reference at scale `t`.  The bound is
independent of which own reference is chosen. -/
theorem jump_own_lower_bound {t r : ℝ} (ht : 0 ≤ t)
    (h : own (jumpFamily t) jumpPoint r) :
    8 * Real.sigmoid t - 12 ≤ r := by
  rw [jump_own_eq_sigmoid ht h]
  have hb := jump_own_bounds ht h
  have hs : Real.sigmoid t ≤ Real.sigmoid (r + 8 + t) :=
    Real.sigmoid_le (by linarith [hb.1])
  linarith

/-- **Every own-reference branch has the same large-scale limit.**  No
continuity, measurability, or selection of a least/greatest solution is needed. -/
theorem tendsto_jumpOwn_atTop (r : ℝ → ℝ)
    (hr : ∀ t : ℝ, 0 ≤ t → own (jumpFamily t) jumpPoint (r t)) :
    Tendsto r atTop (nhds (-4)) := by
  have hlower : Tendsto (fun t : ℝ => 8 * Real.sigmoid t - 12) atTop (nhds (-4)) := by
    have h := (Real.tendsto_sigmoid_atTop.const_mul (8 : ℝ)).sub_const 12
    convert h using 1; norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact jump_own_lower_bound ht (hr t ht)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (jump_own_bounds ht (hr t ht)).2

/-- Along every own-reference branch, the probability of `true` tends to one. -/
theorem tendsto_jumpLaw_true_atTop (r : ℝ → ℝ)
    (hr : ∀ t : ℝ, 0 ≤ t → own (jumpFamily t) jumpPoint (r t)) :
    Tendsto (fun t : ℝ => (jumpFamily t).law jumpPoint (r t) true) atTop (nhds 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Real.tendsto_sigmoid_atTop
    tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hb := jump_own_bounds ht (hr t ht)
    have hr0 : r t ≤ 0 := by linarith [hb.2]
    rw [jump_law_true (t := t) (r := r t) hb.1 hr0]
    exact Real.sigmoid_le (by linarith [hb.1])
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hb := jump_own_bounds ht (hr t ht)
    have hr0 : r t ≤ 0 := by linarith [hb.2]
    rw [jump_law_true (t := t) (r := r t) hb.1 hr0]
    exact Real.sigmoid_le_one _

/-- An explicit own-reference selection, using the existing existence theorem at
nonnegative scales and the constant `-4` at negative scales. -/
noncomputable def jumpSelectedOwn (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then Classical.choose (jump_own_exists ht) else -4

/-- The explicit selection is an own reference at every nonnegative scale. -/
theorem jumpSelectedOwn_isOwn {t : ℝ} (ht : 0 ≤ t) :
    own (jumpFamily t) jumpPoint (jumpSelectedOwn t) := by
  simp only [jumpSelectedOwn, ht, dite_true]
  exact Classical.choose_spec (jump_own_exists ht)

/-- The explicit own-reference selection converges to `-4`. -/
theorem tendsto_jumpSelectedOwn_atTop :
    Tendsto jumpSelectedOwn atTop (nhds (-4)) :=
  tendsto_jumpOwn_atTop jumpSelectedOwn fun _ ht => jumpSelectedOwn_isOwn ht

/-- The explicit selection's probability of `true` converges to one. -/
theorem tendsto_jumpSelectedLaw_true_atTop :
    Tendsto (fun t : ℝ => (jumpFamily t).law jumpPoint (jumpSelectedOwn t) true)
      atTop (nhds 1) :=
  tendsto_jumpLaw_true_atTop jumpSelectedOwn fun _ ht => jumpSelectedOwn_isOwn ht

end SafeAgents.Constrained.ParJumpLimits
