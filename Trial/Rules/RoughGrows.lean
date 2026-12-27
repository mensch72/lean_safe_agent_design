import SafeAgents.Power.CompoundMetric

/-!
# Limits for the example in which errors have to grow

`RoughRule.lean` bounds the error of the metric if the model is only roughly right and the robot
follows the soft rule. The bound grows by a factor with every move. `RoughGrowsFactor.lean` shows by
an example that it has to. This file has the calculations with limits that the example needs. In all
of them the levels belong to a sequence of worlds, numbered by `j`, in which some differences grow
without bound.

* `firstChance β y z`: the chance that the soft rule gives to the first of two actions with the
  long-term levels `y` and `z`.
* `firstChance_tends`: if the second action is better by more and more bits, this chance is about
  `2^(−β(z−y))`.
* `level_tends`: a power level `levelI ζ (1 + A 2^(ζX))` is about `X + (1/ζ) log₂ A` for large `X`.
* `low_tends`: a long-term level is about the present power plus a constant, if everything that
  comes later is much greater than the present power.
-/

namespace SafeAgents.Rough

open Filter Topology

/-- **the chance of the first of two actions under the soft rule.**

* `β`: how decidedly the robot acts
* `y`: the long-term level after the first action
* `z`: the long-term level after the second action

The result is a number. -/
noncomputable def firstChance (β y z : ℝ) : ℝ :=
  (2 : ℝ) ^ (β * y) / ((2 : ℝ) ^ (β * y) + (2 : ℝ) ^ (β * z))

/-- the chance lies strictly between 0 and 1.

* `β`: how decidedly the robot acts
* `y`: the long-term level after the first action
* `z`: the long-term level after the second action

The result is the two inequalities. -/
theorem firstChance_mem (β y z : ℝ) : 0 < firstChance β y z ∧ firstChance β y z < 1 := by
  have h1 : (0 : ℝ) < 2 ^ (β * y) := Real.rpow_pos_of_pos two_pos _
  have h2 : (0 : ℝ) < 2 ^ (β * z) := Real.rpow_pos_of_pos two_pos _
  exact ⟨div_pos h1 (add_pos h1 h2), (div_lt_one (add_pos h1 h2)).2 (lt_add_of_pos_right _ h2)⟩

/-- the chance in bits.

* `β`: how decidedly the robot acts
* `y`: the long-term level after the first action
* `z`: the long-term level after the second action

The result is the equation. -/
theorem firstChance_bits (β y z : ℝ) : Real.logb 2 (firstChance β y z) =
    -(β * (z - y)) - Real.logb 2 (1 + (2 : ℝ) ^ (-(β * (z - y)))) := by
  have h1 : (0 : ℝ) < 2 ^ (β * y) := Real.rpow_pos_of_pos two_pos _
  have h2 : (0 : ℝ) < 2 ^ (β * z) := Real.rpow_pos_of_pos two_pos _
  have h3 : (0 : ℝ) < 2 ^ (-(β * (z - y))) := Real.rpow_pos_of_pos two_pos _
  have e : (2 : ℝ) ^ (-(β * (z - y))) = 2 ^ (β * y) / 2 ^ (β * z) := by
    rw [← Real.rpow_sub two_pos]
    ring_nf
  have e2 : firstChance β y z = 2 ^ (-(β * (z - y))) / (1 + 2 ^ (-(β * (z - y)))) := by
    rw [e, firstChance]
    field_simp
    ring
  rw [e2, Real.logb_div h3.ne' (by positivity), Real.logb_rpow two_pos (by norm_num)]

variable {u X : ℕ → ℝ}

/-- a power of two with an exponent that falls without bound gets as small as one likes.

* `X`: a sequence of numbers that grows without bound (implicit)
* `c`: a positive factor (implicit)
* `hc`: `0 < c`
* `hX`: `Filter.Tendsto X Filter.atTop Filter.atTop`

The result is the limit. -/
theorem small_tends {c : ℝ} (hc : 0 < c) (hX : Tendsto X atTop atTop) :
    Tendsto (fun j => (2 : ℝ) ^ (-(c * X j))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => c * X j) atTop atTop := hX.const_mul_atTop hc
  have h2 : Tendsto (fun x : ℝ => (2 : ℝ) ^ (-x)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero
    refine (this.comp (tendsto_id.const_mul_atTop (Real.log_pos one_lt_two))).congr fun x => ?_
    rw [Real.rpow_def_of_pos two_pos]
    simp
  exact h2.comp h1

/-- **if the second action is better by more and more bits, the first one has the chance
`2^(−β(z−y))`, up to a factor that tends to 1.**

* `β`: how decidedly the robot acts (implicit)
* `hβ`: `0 < β`
* `y`: the long-term level after the first action, for each `j` (implicit)
* `z`: the long-term level after the second action, for each `j` (implicit)
* `h`: `Filter.Tendsto (fun j ↦ z j - y j) Filter.atTop Filter.atTop`

The result is the limit, in bits. -/
theorem firstChance_tends {β : ℝ} (hβ : 0 < β) {y z : ℕ → ℝ}
    (h : Tendsto (fun j => z j - y j) atTop atTop) :
    Tendsto (fun j => Real.logb 2 (firstChance β (y j) (z j)) + β * (z j - y j)) atTop (𝓝 0) := by
  have h1 := small_tends hβ h
  have h2 : Tendsto (fun j => -Real.logb 2 (1 + (2 : ℝ) ^ (-(β * (z j - y j))))) atTop (𝓝 0) := by
    have h3 : ContinuousAt (fun x : ℝ => -Real.logb 2 (1 + x)) 0 := by
      refine ContinuousAt.neg (ContinuousAt.div_const ?_ _)
      exact (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
    have h4 := h3.tendsto.comp h1
    simpa [Function.comp_def] using h4
  refine h2.congr fun j => ?_
  rw [firstChance_bits]
  ring

/-- **for a large next power the 1 in the formula of the metric does not matter.** The level is the
next power plus the constant `(1/ζ) log₂ A`, up to an error that tends to 0.

* `X`: a sequence of numbers that grows without bound (implicit)
* `A`: a positive factor (implicit)
* `ζ`: how much certainty counts (implicit)
* `hA`: `0 < A`
* `hζ`: `0 < ζ`
* `hX`: `Filter.Tendsto X Filter.atTop Filter.atTop`

The result is the limit. -/
theorem level_tends {A ζ : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hX : Tendsto X atTop atTop) :
    Tendsto (fun j => levelI ζ (1 + A * (2 : ℝ) ^ (ζ * X j)) - X j) atTop
      (𝓝 (1 / ζ * Real.logb 2 A)) := by
  have h1 := small_tends hζ hX
  have h3 : ContinuousAt (fun x : ℝ => 1 / ζ * Real.logb 2 (x + A)) 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.div_const ?_ _)
    exact (Real.continuousAt_log (by simpa using hA.ne')).comp (by fun_prop)
  have h4 := h3.tendsto.comp h1
  rw [zero_add] at h4
  refine h4.congr fun j => ?_
  have h5 : (0 : ℝ) < 2 ^ (ζ * X j) := Real.rpow_pos_of_pos two_pos _
  have h6 : (0 : ℝ) < 2 ^ (-(ζ * X j)) := Real.rpow_pos_of_pos two_pos _
  have e : 1 + A * (2 : ℝ) ^ (ζ * X j) = 2 ^ (ζ * X j) * (2 ^ (-(ζ * X j)) + A) := by
    rw [mul_add, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_comm A]
  show 1 / ζ * Real.logb 2 (2 ^ (-(ζ * X j)) + A) = _
  rw [levelI, e, Real.logb_mul h5.ne' (by positivity), Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

/-- **if everything that comes later is much greater than the present power, the long-term level
follows the present power.** It is the present power plus the constant `−(1/η) log₂ K`, up to an
error that tends to 0.

* `K`: the weight of the present power (implicit)
* `δ`: the discount factor of the move (implicit)
* `η`: how much more a fall of power counts than a rise, over time (implicit)
* `hK`: `0 < K`
* `hη`: `0 < η`
* `h`: the chance of the first action, for each `j` (implicit)
* `i`: the present power, for each `j` (implicit)
* `y`: the long-term level after the first action, for each `j` (implicit)
* `z`: the long-term level after the second action, for each `j` (implicit)
* `h0`: `∀ (j : ℕ), 0 ≤ h j`
* `h1`: `∀ (j : ℕ), h j ≤ 1`
* `hy`: `Filter.Tendsto (fun j ↦ y j - i j) Filter.atTop Filter.atTop`
* `hz`: `Filter.Tendsto (fun j ↦ z j - i j) Filter.atTop Filter.atTop`
* `hδ`: `0 ≤ δ`

The result is the limit. -/
theorem low_tends {K δ η : ℝ} (hK : 0 < K) (hη : 0 < η) {h i y z : ℕ → ℝ}
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hy : Tendsto (fun j => y j - i j) atTop atTop)
    (hz : Tendsto (fun j => z j - i j) atTop atTop) (hδ : 0 ≤ δ) :
    Tendsto (fun j => levelL η ((2 : ℝ) ^ (-(η * i j)) * K +
      δ * (h j * (2 : ℝ) ^ (-(η * y j)) + (1 - h j) * (2 : ℝ) ^ (-(η * z j)))) - i j) atTop
      (𝓝 (-(1 / η) * Real.logb 2 K)) := by
  have a1 := small_tends hη hy
  have a2 := small_tends hη hz
  have a3 : Tendsto (fun j => δ * (h j * (2 : ℝ) ^ (-(η * (y j - i j))) +
      (1 - h j) * (2 : ℝ) ^ (-(η * (z j - i j))))) atTop (𝓝 0) := by
    have b : Tendsto (fun j => δ * ((2 : ℝ) ^ (-(η * (y j - i j))) +
        (2 : ℝ) ^ (-(η * (z j - i j))))) atTop (𝓝 0) := by
      simpa using (a1.add a2).const_mul δ
    refine squeeze_zero (fun j => ?_) (fun j => ?_) b
    · have c1 : (0 : ℝ) < 2 ^ (-(η * (y j - i j))) := Real.rpow_pos_of_pos two_pos _
      have c2 : (0 : ℝ) < 2 ^ (-(η * (z j - i j))) := Real.rpow_pos_of_pos two_pos _
      exact mul_nonneg hδ (add_nonneg (mul_nonneg (h0 j) c1.le)
        (mul_nonneg (sub_nonneg.2 (h1 j)) c2.le))
    · have c1 : (0 : ℝ) < 2 ^ (-(η * (y j - i j))) := Real.rpow_pos_of_pos two_pos _
      have c2 : (0 : ℝ) < 2 ^ (-(η * (z j - i j))) := Real.rpow_pos_of_pos two_pos _
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hδ
      · exact mul_le_of_le_one_left c1.le (h1 j)
      · exact mul_le_of_le_one_left c2.le (sub_le_self _ (h0 j))
  have h3 : ContinuousAt (fun x : ℝ => -(1 / η) * Real.logb 2 (K + x)) 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.div_const ?_ _)
    exact (Real.continuousAt_log (by simpa using hK.ne')).comp (by fun_prop)
  have h4 := h3.tendsto.comp a3
  rw [add_zero] at h4
  refine h4.congr fun j => ?_
  have c1 : (0 : ℝ) < 2 ^ (-(η * (y j - i j))) := Real.rpow_pos_of_pos two_pos _
  have c2 : (0 : ℝ) < 2 ^ (-(η * (z j - i j))) := Real.rpow_pos_of_pos two_pos _
  have c3 : (0 : ℝ) < 2 ^ (-(η * i j)) := Real.rpow_pos_of_pos two_pos _
  have e1 : (2 : ℝ) ^ (-(η * y j)) = 2 ^ (-(η * i j)) * 2 ^ (-(η * (y j - i j))) := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  have e2 : (2 : ℝ) ^ (-(η * z j)) = 2 ^ (-(η * i j)) * 2 ^ (-(η * (z j - i j))) := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  have c4 : 0 < K + δ * (h j * (2 : ℝ) ^ (-(η * (y j - i j))) +
      (1 - h j) * (2 : ℝ) ^ (-(η * (z j - i j)))) :=
    add_pos_of_pos_of_nonneg hK (mul_nonneg hδ (add_nonneg (mul_nonneg (h0 j) c1.le)
      (mul_nonneg (sub_nonneg.2 (h1 j)) c2.le)))
  show -(1 / η) * Real.logb 2 (K + δ * _) = _
  rw [levelL, e1, e2, show (2 : ℝ) ^ (-(η * i j)) * K + δ * (h j * (2 ^ (-(η * i j)) *
    2 ^ (-(η * (y j - i j)))) + (1 - h j) * (2 ^ (-(η * i j)) * 2 ^ (-(η * (z j - i j))))) =
    2 ^ (-(η * i j)) * (K + δ * (h j * (2 : ℝ) ^ (-(η * (y j - i j))) +
      (1 - h j) * (2 : ℝ) ^ (-(η * (z j - i j))))) by ring,
    Real.logb_mul c3.ne' c4.ne', Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

end SafeAgents.Rough
