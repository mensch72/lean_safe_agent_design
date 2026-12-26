import Trial.Power.VersionsTimeFlowEnds

/-!
# Three effects of time on long-term power, with their scales

If long-term power reads the worst or the best end of a move, every effect of real waits is a step
on a convex scale for distances (`Trial/Power/VersionsTimeFlowEnds.lean`). Here are three of them.
The distance is that between the later value and the present power.

* `pullBy_scales`: The distance shrinks by a fixed amount per unit of time. The scale is linear.
* `expPull_scales`: Exponential discounting, where a wait takes a fixed share of every distance. The
  scale is the logarithm.
* `hyperPull_scales`: Hyperbolic discounting of the distance, where great distances shrink faster
  than in proportion. The scale is `1/(k u)`.
-/

namespace SafeAgents

namespace WholeLow

open Set Filter Topology

/-- if one knows a distance with a given place, the way back from this place leads to it.

* `φ`: the scale (implicit)
* `h`: it falls strictly and is convex
* `v`, `c`: the distance and the place (implicit)
* `hv`: the distance is positive
* `e`: the place is its place

The result is the equation. -/
theorem IsScale.inv_eq {φ : ℝ → ℝ} (h : IsScale φ) {v c : ℝ} (hv : 0 < v) (e : φ v = c) :
    scaleInv φ c = v := e ▸ scaleInv_apply h.anti hv

/-- **the linear scale.**

* `k`: the amount per unit of time (implicit)
* `hk`: it is positive

The result is that `−u/k` falls strictly and is convex. -/
theorem isScale_linear {k : ℝ} (hk : 0 < k) : IsScale fun u => -(u / k) := by
  refine ⟨fun x _ y _ hxy => neg_lt_neg (div_lt_div_of_pos_right hxy hk), convex_Ioi 0, ?_⟩
  intro x _ y _ a b _ _ _
  refine le_of_eq ?_
  simp only [smul_eq_mul]
  ring

/-- **an effect of time that is not linear in the distance**: the later value moves towards the
present power by the same amount `k` per unit of time, whatever the distance is. On both sides its
scale is linear.

* `k`: the amount per unit of time (implicit)
* `hk`: it is positive
* `d`: the wait (implicit)
* `hd`: it is not negative
* `u`: the distance

The result is the equation. -/
theorem pullBy_scales {k : ℝ} (hk : 0 < k) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    pullBy k d u = scalePull (fun u => -(u / k)) (fun u => -(u / k)) d u := by
  have h := isScale_linear hk
  have hkd := mul_nonneg hk.le hd
  have key : ∀ u, 0 < u → scaleInv (fun u => -(u / k)) (-(u / k) + d) = max (u - k * d) 0 := by
    intro u hu
    rcases lt_or_ge (k * d) u with h1 | h1
    · rw [max_eq_left (sub_pos.2 h1).le]
      refine h.inv_eq (sub_pos.2 h1) ?_
      field_simp
      ring
    · rw [max_eq_right (sub_nonpos.2 h1)]
      refine scaleInv_beyond fun v hv => ?_
      have h2 : u / k ≤ d := (div_le_iff₀' hk).2 h1
      linarith [div_pos hv hk]
  refine eq_scalePull ((isPull_pullBy hk.le).rest d hd) (fun u hu => ?_) (fun u hu => ?_) u
  · rw [key u hu, pullBy, min_eq_right (by linarith)]
  · rw [key u hu, pullBy, max_eq_right (le_min (by linarith) (by linarith)), ← min_neg_neg,
      neg_zero]
    exact congrArg (min · 0) (by ring)

/-- **the logarithm as a scale.**

* `ω`: the discount rate (implicit)
* `hω`: it is positive

The result is that `−(ln u)/ω` falls strictly and is convex. -/
theorem isScale_log {ω : ℝ} (hω : 0 < ω) : IsScale fun u => -(Real.log u / ω) := by
  refine ⟨fun x hx y _ hxy => neg_lt_neg (div_lt_div_of_pos_right (Real.log_lt_log hx hxy) hω), ?_⟩
  have h := (strictConcaveOn_log_Ioi.concaveOn.neg).smul (inv_pos.2 hω).le
  refine h.congr fun u _ => ?_
  show ω⁻¹ * -Real.log u = -(Real.log u / ω)
  rw [div_eq_inv_mul, mul_neg]

/-- **exponential discounting**: a wait takes a fixed share of every distance. Its scale is the
logarithm, on both sides.

* `ω`: the discount rate (implicit)
* `hω`: it is positive
* `d`: the wait
* `u`: the distance

The result is the equation. -/
theorem expPull_scales {ω : ℝ} (hω : 0 < ω) (d u : ℝ) : expFactor ω d * u
    = scalePull (fun u => -(Real.log u / ω)) (fun u => -(Real.log u / ω)) d u := by
  have h := isScale_log hω
  have key : ∀ u, 0 < u → scaleInv (fun u => -(Real.log u / ω)) (-(Real.log u / ω) + d)
      = expFactor ω d * u := fun u hu => by
    refine h.inv_eq (mul_pos (expFactor_pos ω d) hu) ?_
    show -(Real.log (Real.exp (-(ω * d)) * u) / ω) = _
    rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
    field_simp
    ring
  refine eq_scalePull (g := fun d u => expFactor ω d * u) (mul_zero _) (fun u hu => (key u hu).symm)
    (fun u hu => ?_) u
  rw [key u hu]
  exact mul_neg _ _

/-- **the inverse as a scale.**

* `k`: a number (implicit)
* `hk`: it is positive

The result is that `1/(k u)` falls strictly and is convex. -/
theorem isScale_inv {k : ℝ} (hk : 0 < k) : IsScale fun u => (k * u)⁻¹ := by
  refine ⟨fun x hx y _ hxy => inv_strictAnti₀ (mul_pos hk hx) (mul_lt_mul_of_pos_left hxy hk), ?_⟩
  have h := ((strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)).convexOn).smul
    (inv_pos.2 hk).le
  refine h.congr fun u _ => ?_
  show k⁻¹ * u ^ (-1 : ℤ) = (k * u)⁻¹
  rw [zpow_neg_one, mul_inv]

/-- **hyperbolic discounting of the distance**: great distances shrink faster than in proportion.
Its scale is `1/(k u)`, on both sides.

* `k`: the number that says how fast (implicit)
* `hk`: it is positive
* `d`: the wait (implicit)
* `hd`: it is not negative
* `u`: the distance

The result is the equation. -/
theorem hyperPull_scales {k : ℝ} (hk : 0 < k) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    u / (1 + k * d * |u|) = scalePull (fun u => (k * u)⁻¹) (fun u => (k * u)⁻¹) d u := by
  have h := isScale_inv hk
  have key : ∀ u, 0 < u → scaleInv (fun u => (k * u)⁻¹) ((k * u)⁻¹ + d) = u / (1 + k * d * |u|) :=
    fun u hu => by
      have h1 : 0 < 1 + k * d * u := by positivity
      rw [abs_of_pos hu]
      refine h.inv_eq (div_pos hu h1) ?_
      field_simp
  refine eq_scalePull (g := fun d u => u / (1 + k * d * |u|)) (zero_div _)
    (fun u hu => (key u hu).symm) (fun u hu => ?_) u
  rw [key u hu, abs_neg, neg_div]

end WholeLow

end SafeAgents
