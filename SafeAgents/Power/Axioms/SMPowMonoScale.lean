import SafeAgents.Axiomatics.Steps

/-!
# The scaling argument for the power form of an inner function

If every `c ∈ (0, 1)` keeps the strict order of the sums `f x + f y` of the pairs
`0 ≤ x ≤ y ≤ 1`, `y > 0`, for a continuous `f` strictly increasing on `[0, 1]` with `f 0 = 0`,
then `f` is a power on `[0, 1]` (`SMPowMono.power_of_scale`): by continuity the scaling keeps the
Jensen equalities (`SMPowMono.scale_eq`, `SMPowMono.scale_pairs`), so it multiplies `f`
(`SMPowMono.mul_of_scale`, by F2, `jensen_pairs_unique`), and `f` is a power
(`SMPowMono.power_of_mul`, by F3, `halfLine_affine`).  Used by `SMPowMono.lean` and
`TickPowMono.lean`; no situations here.
-/

namespace SafeAgents

namespace SMPowMono

open Set

section Pure

variable {f : ℝ → ℝ}

/-- **the pairs of the scaling argument**: `0 ≤ x ≤ y ≤ 1` and `y > 0`.

* `x`: the smaller entry
* `y`: the larger entry

The result is the proposition. -/
def PairOK (x y : ℝ) : Prop := 0 ≤ x ∧ x ≤ y ∧ 0 < y ∧ y ≤ 1

/-- A product of `c ∈ (0, 1]` and `t ∈ [0, 1]` lies in `[0, 1]`.

* `c`: the factor (implicit)
* `t`: the point (implicit)
* `hc0`: `0 < c`
* `hc1`: `c ≤ 1`
* `ht`: `t ∈ [0, 1]`

The result is `c * t ∈ [0, 1]`. -/
theorem mul_mem_Icc {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    c * t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hc0.le ht.1, (mul_le_mul hc1 ht.2 ht.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- The pair `(z, z)` is a pair of the argument for `z ∈ (0, 1]`.

* `z`: the entry (implicit)
* `hz0`: `0 < z`
* `hz1`: `z ≤ 1`

The result is `PairOK z z`. -/
theorem pairOK_diag {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) : PairOK z z :=
  ⟨hz0.le, le_rfl, hz0, hz1⟩

/-- **The scaling keeps the equalities with a diagonal pair**: if `f x + f y = 2 f z`, then
`f (c x) + f (c y) = 2 f (c z)`; by the strict order kept for the nearby pairs `(z', z')` and the
continuity of `f`.

* `f`: the inner function (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c ≤ 1`
* `hlt`: the scaling by `c` keeps the strict order of the sums `f x + f y` of the pairs
* `x`, `y`, `z`: the points (implicit)
* `hxy`: `PairOK x y`
* `hz`: `z ∈ [0, 1]`
* `h`: `f x + f y = 2 * f z`

The result is `f (c * x) + f (c * y) = 2 * f (c * z)`. -/
theorem scale_eq (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlt : ∀ x y x' y', PairOK x y → PairOK x' y' → f x + f y < f x' + f y' →
      f (c * x) + f (c * y) < f (c * x') + f (c * y'))
    {x y z : ℝ} (hxy : PairOK x y) (hz : z ∈ Icc (0 : ℝ) 1) (h : f x + f y = 2 * f z) :
    f (c * x) + f (c * y) = 2 * f (c * z) := by
  obtain ⟨hx0, hxy', hy0, hy1⟩ := hxy
  have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hxy'.trans hy1⟩
  have hym : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy1⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfx0 : 0 ≤ f x := hf0 ▸ hfm.monotoneOn h0m hxm hx0
  have hfy0 : 0 < f y := hf0 ▸ hfm h0m hym hy0
  -- `z` is positive
  have hz0 : 0 < z := by
    rcases hz.1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', hf0] at h
      linarith
  -- the continuity of `t ↦ f (c t)` at `z`
  have hφ : ContinuousWithinAt (fun t => f (c * t)) (Icc 0 1) z := by
    exact (hfc.comp (continuousOn_const.mul continuousOn_id) fun t ht =>
      mul_mem_Icc hc0 hc1 ht) z hz
  rcases hz.2.lt_or_eq with hz1 | hz1
  · rcases lt_trichotomy (f (c * x) + f (c * y)) (2 * f (c * z)) with hL | hL | hL
    · -- a point `t < z` with `2 f (c t)` above the left side
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hφ
        ((2 * f (c * z) - (f (c * x) + f (c * y))) / 2) (by linarith)
      set t := max (z / 2) (z - δ / 2) with ht
      have ht0 : 0 < t := lt_max_of_lt_left (half_pos hz0)
      have htz : t < z := max_lt (half_lt_self hz0) (by linarith)
      have htm : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, htz.le.trans hz.2⟩
      have hd : dist t z < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · have := le_max_right (z / 2) (z - δ / 2)
          linarith
        · linarith
      have hv := hδ' htm hd
      rw [Real.dist_eq, abs_lt] at hv
      have hft : f t < f z := hfm htm hz htz
      have := hlt t t x y (pairOK_diag ht0 htm.2) ⟨hx0, hxy', hy0, hy1⟩ (by linarith)
      linarith [hv.1]
    · exact hL
    · -- a point `t > z` with `2 f (c t)` below the left side
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hφ
        ((f (c * x) + f (c * y) - 2 * f (c * z)) / 2) (by linarith)
      set t := min ((z + 1) / 2) (z + δ / 2) with ht
      have hzt : z < t := lt_min (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (min_le_left _ _).trans (by linarith)
      have htm : t ∈ Icc (0 : ℝ) 1 := ⟨hz0.le.trans hzt.le, ht1⟩
      have hd : dist t z < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · linarith
        · have := min_le_right ((z + 1) / 2) (z + δ / 2)
          linarith
      have hv := hδ' htm hd
      rw [Real.dist_eq, abs_lt] at hv
      have hft : f z < f t := hfm hz htm hzt
      have := hlt x y t t ⟨hx0, hxy', hy0, hy1⟩ (pairOK_diag (hz0.trans hzt) ht1) (by linarith)
      linarith [hv.2]
  · -- `z = 1`: then `x = y = 1`
    subst hz1
    have hfx1 : f x ≤ f 1 := hfm.monotoneOn hxm h1m hxm.2
    have hfy1 : f y ≤ f 1 := hfm.monotoneOn hym h1m hy1
    have ex : x = 1 := hfm.injOn hxm h1m (by linarith)
    have ey : y = 1 := hfm.injOn hym h1m (by linarith)
    rw [ex, ey]
    ring

/-- **The scaling keeps every Jensen equality on `[0, 1]`**: `scale_eq`, for every order of
`x` and `y`.

* `f`: the inner function (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c ≤ 1`
* `hlt`: the scaling by `c` keeps the strict order of the sums `f x + f y` of the pairs
* `x`: the first point

The result is: for `x, y, z ∈ [0, 1]` with `f x + f y = 2 f z`, `f (c x) + f (c y) = 2 f (c z)`.
-/
theorem scale_pairs (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlt : ∀ x y x' y', PairOK x y → PairOK x' y' → f x + f y < f x' + f y' →
      f (c * x) + f (c * y) < f (c * x') + f (c * y')) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, f x + f y = 2 * f z →
      f (c * x) + f (c * y) = 2 * f (c * z) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have key : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, x ≤ y →
      f x + f y = 2 * f z → f (c * x) + f (c * y) = 2 * f (c * z) := by
    intro x hx y hy z hz hxy h
    rcases hy.1.lt_or_eq with hy0 | hy0
    · exact scale_eq hfc hfm hf0 hc0 hc1 hlt ⟨hx.1, hxy, hy0, hy.2⟩ hz h
    · -- `y = 0`, so `x = 0` and `z = 0`
      subst hy0
      have hx0 : x = 0 := le_antisymm hxy hx.1
      subst hx0
      rw [hf0] at h
      have hz0 : z = 0 := hfm.injOn hz h0m (by rw [hf0]; linarith)
      subst hz0
      ring
  intro x hx y hy z hz h
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy z hz hxy h
  · rw [add_comm] at h ⊢
    exact key y hy x hx z hz hxy h

/-- **The scaling multiplies `f`**: by `scale_pairs` and the uniqueness of the Jensen pairs
(`jensen_pairs_unique`), `x ↦ f (c x)` is affine in `f`, and 0 at 0.

* `f`: the inner function (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c ≤ 1`
* `hlt`: the scaling by `c` keeps the strict order of the sums `f x + f y` of the pairs

The result is some `a` with `f (c x) = a f x` on `[0, 1]`. -/
theorem mul_of_scale (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlt : ∀ x y x' y', PairOK x y → PairOK x' y' → f x + f y < f x' + f y' →
      f (c * x) + f (c * y) < f (c * x') + f (c * y')) :
    ∃ a : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f (c * x) = a * f x := by
  refine jensen_pairs_unique hfc hfm hf0 ?_ (by rw [mul_zero, hf0])
    (scale_pairs hfc hfm hf0 hc0 hc1 hlt)
  exact hfc.comp (continuousOn_const.mul continuousOn_id) fun t ht => mul_mem_Icc hc0 hc1 ht

/-- **F3 for the multiplicative equation on `[0, 1]`**: if every `c ∈ (0, 1)` multiplies `f`,
then `f` is a power, `f x = α x^ζ` with `ζ > 0`; by the shift equation on a half-line
(`halfLine_affine`) for `u ↦ log f (e^{−u})`.

* `f`: the inner function (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hmul`: every `c ∈ (0, 1)` has some `a` with `f (c x) = a f x` on `[0, 1]`

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_mul (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0)
    (hmul : ∀ c, 0 < c → c < 1 → ∃ a : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f (c * x) = a * f x) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ := by
  have hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < f x := fun x hx =>
    hf0 ▸ hfm ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hmem : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ∈ Ioc (0 : ℝ) 1 := fun u hu =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 hu)⟩
  have hHc : ContinuousOn (fun u => Real.log (f (Real.exp (-u)))) (Ici 0) := by
    refine ContinuousOn.log (hfc.comp (by fun_prop) fun u hu => ?_) fun u hu => ?_
    · exact ⟨(hmem u hu).1.le, (hmem u hu).2⟩
    · exact (hpos _ (hmem u hu)).ne'
  have hshift : ∀ t, 0 < t → ∀ u, 0 ≤ u → ∀ v, 0 ≤ v →
      Real.log (f (Real.exp (-(u + t)))) - Real.log (f (Real.exp (-u))) =
        Real.log (f (Real.exp (-(v + t)))) - Real.log (f (Real.exp (-v))) := by
    intro t ht u hu v hv
    have hc0 : 0 < Real.exp (-t) := Real.exp_pos _
    have hc1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨a, ha⟩ := hmul _ hc0 hc1
    have key : ∀ w : ℝ, 0 ≤ w → Real.log (f (Real.exp (-(w + t)))) =
        Real.log a + Real.log (f (Real.exp (-w))) := by
      intro w hw
      have hx := hmem w hw
      have e : Real.exp (-(w + t)) = Real.exp (-t) * Real.exp (-w) := by
        rw [neg_add, Real.exp_add, mul_comm]
      have hfa := ha _ ⟨hx.1.le, hx.2⟩
      have hfx := hpos _ hx
      have hcx : 0 < f (Real.exp (-t) * Real.exp (-w)) := by
        rw [← e]
        exact hpos _ (hmem _ (by linarith))
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hfa
        linarith
      rw [e, hfa, Real.log_mul ha0 hfx.ne']
    rw [key u hu, key v hv]
    ring
  obtain ⟨a, b, hab⟩ := halfLine_affine (s₀ := 0) hHc hshift
  have hform : ∀ x ∈ Ioc (0 : ℝ) 1, f x = Real.exp b * x ^ (-a) := by
    intro x hx
    have hu : 0 ≤ -Real.log x := neg_nonneg.2 (Real.log_nonpos hx.1.le hx.2)
    have hex : Real.exp (-(-Real.log x)) = x := by rw [neg_neg, Real.exp_log hx.1]
    have hfx := hpos x hx
    have := hab _ hu
    rw [hex] at this
    rw [← Real.exp_log hfx, this, Real.rpow_def_of_pos hx.1, ← Real.exp_add]
    congr 1
    ring
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hone : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hζ : 0 < -a := by
    have hlt : f (1 / 2) < f 1 :=
      hfm ⟨hhalf.1.le, hhalf.2⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num)
    rw [hform _ hhalf, hform _ hone, Real.one_rpow, mul_one] at hlt
    have h1 : (1 / 2 : ℝ) ^ (-a) < 1 := by
      have := Real.exp_pos b
      by_contra hn
      push Not at hn
      nlinarith
    rcases (Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h1 with h | h
    · norm_num at h
    · exact h.2
  refine ⟨Real.exp b, -a, hζ, fun x hx => ?_⟩
  rcases hx.1.lt_or_eq with hx0 | hx0
  · exact hform x ⟨hx0, hx.2⟩
  · subst hx0
    rw [hf0, Real.zero_rpow hζ.ne', mul_zero]

/-- **The scaling argument**: if every `c ∈ (0, 1)` keeps the strict order of the sums of the
pairs, then `f` is a power (`mul_of_scale`, `power_of_mul`).

* `f`: the inner function (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hlt`: every `c ∈ (0, 1)` keeps the strict order of the sums `f x + f y` of the pairs

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_scale (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0)
    (hlt : ∀ c, 0 < c → c < 1 → ∀ x y x' y', PairOK x y → PairOK x' y' →
      f x + f y < f x' + f y' → f (c * x) + f (c * y) < f (c * x') + f (c * y')) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ :=
  power_of_mul hfc hfm hf0 fun c hc0 hc1 =>
    mul_of_scale hfc hfm hf0 hc0 hc1.le (hlt c hc0 hc1)

end Pure

/-- An increasing `f` with `f 0 = 0` is not negative on `[0, 1]`.

* `f`: the function (implicit)
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `x`: the point (implicit)
* `hx`: `x ∈ [0, 1]`

The result is `0 ≤ f x`. -/
theorem f_nonneg {f : ℝ → ℝ} (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ f x :=
  hf0 ▸ hfm.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1

/-- An increasing `f` with `f 0 = 0` is positive on `(0, 1]`.

* `f`: the function (implicit)
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `x`: the point (implicit)
* `hx0`: `0 < x`
* `hx1`: `x ≤ 1`

The result is `0 < f x`. -/
theorem f_pos {f : ℝ → ℝ} (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < f x :=
  hf0 ▸ hfm ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1⟩ hx0

end SMPowMono

end SafeAgents
