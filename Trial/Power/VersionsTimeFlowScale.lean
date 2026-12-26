import Trial.Power.VersionsTimeFlow

/-!
# The scales of the effect of time

`Trial/Power/VersionsTimeFlow.lean` shows that every effect of real waits on distances is a step on
a scale: `f d u = φ⁻¹(φ u + d)`. This file says which scales occur.

* **`isShrink_iff`**: The effects of time (`IsShrink`) are exactly those that are given by a scale
  that falls strictly and is convex (`IsScale`). Convex means here: the smaller a distance is, the
  more slowly it shrinks. This comes from the demand that the difference between two distances does
  not grow.
* `scale_unique`: The scale is fixed up to a constant that is added.
-/

namespace SafeAgents

namespace WholeLow

open Set Filter Topology

/-- **a scale for distances**: it falls strictly on the positive distances, and it is convex there.

* `φ`: the scale

The result is a proposition, the conjunction of the fields. -/
structure IsScale (φ : ℝ → ℝ) : Prop where
  /-- a greater distance has a smaller place -/
  anti : StrictAntiOn φ (Ioi 0)
  /-- the scale is convex -/
  convex : ConvexOn ℝ (Ioi 0) φ

/-! ### The scale of an effect of time is convex -/

namespace IsShrink

variable {f : ℝ → ℝ → ℝ} (h : IsShrink f)

include h

/-- in `n` equal waits in a row a distance loses at most `n` times what it loses in the first.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `s`, `y`: one of the waits and the distance (implicit)
* `hs`, `hy`: they are not negative
* `n`: the number of the waits

The result is the inequality. -/
theorem steps_near {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (n : ℕ) :
    y - f (n * s) y ≤ n * (y - f s y) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, zero_mul, h.zero y hy, sub_self]
  | succ n ih =>
    have h1 : 0 ≤ (n : ℝ) * s := mul_nonneg n.cast_nonneg hs
    have e := h.add s (n * s) hs h1 y hy
    have h2 := h.mem h1 hy
    have h3 := h.slow s hs _ _ h2.1 h2.2
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, e]
    linarith

/-- in `n` equal waits in a row, a distance that stays at least `y` loses at least `n` times what
`y` loses in one of them.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `s`, `y`, `z`: one of the waits, the smaller and the greater distance (implicit)
* `hs`, `hy`, `hz`: they are not negative
* `n`: the number of the waits
* `hn`: after them at least `y` is left of `z`

The result is the inequality. -/
theorem steps_far {s y z : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (hz : 0 ≤ z) (n : ℕ)
    (hn : y ≤ f (n * s) z) : n * (y - f s y) ≤ z - f (n * s) z := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, zero_mul, h.zero z hz, sub_self]
  | succ n ih =>
    have h1 : 0 ≤ (n : ℝ) * s := mul_nonneg n.cast_nonneg hs
    have e := h.add s (n * s) hs h1 z hz
    have e' : ((n + 1 : ℕ) : ℝ) * s = s + n * s := by rw [Nat.cast_succ]; ring
    rw [e', e] at hn ⊢
    rw [Nat.cast_succ, add_mul, one_mul]
    have h2 : y ≤ f (n * s) z := hn.trans (h.mem hs (h.mem h1 hz).1).2
    have h3 := h.slow s hs _ _ hy h2
    linarith [ih h2]

/-- **a greater distance shrinks at least as fast.**

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `x`, `y`, `z`: three distances (implicit)
* `hx`, `hxy`, `hyz`: `0 < x < y < z`
* `d₁`, `d₂`: two waits (implicit)
* `h1`: it is not negative
* `h2`: it is positive
* `e1`: in `d₁` the distance `z` becomes `y`
* `e2`: in `d₂` the distance `y` becomes `x`

The result compares the two speeds, without a division. -/
theorem speed {x y z d₁ d₂ : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (h1 : 0 ≤ d₁)
    (h2 : 0 < d₂) (e1 : f d₁ z = y) (e2 : f d₂ y = x) : d₁ * (y - x) ≤ d₂ * (z - y) := by
  by_contra hc
  have hη : 0 < d₁ * (y - x) - d₂ * (z - y) := sub_pos.2 (not_le.1 hc)
  obtain ⟨M, hM⟩ := exists_nat_gt (d₂ * (y - x) / (d₁ * (y - x) - d₂ * (z - y)))
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hM0 : 0 < (M : ℝ) := (div_nonneg (mul_nonneg h2.le (sub_pos.2 hxy).le) hη.le).trans_lt hM
  rw [div_lt_iff₀ hη] at hM
  set s := d₂ / M with hs
  have hs0 : 0 < s := div_pos h2 hM0
  have e3 : (M : ℝ) * s = d₂ := mul_div_cancel₀ _ hM0.ne'
  have h3 := h.steps_near hs0.le hy.le M
  rw [e3, e2] at h3
  have h4 := Nat.floor_le (div_nonneg h1 hs0.le)
  have h5 := Nat.lt_floor_add_one (d₁ / s)
  set N := ⌊d₁ / s⌋₊
  rw [le_div_iff₀ hs0] at h4
  rw [div_lt_iff₀ hs0] at h5
  have h6 : y ≤ f (N * s) z := e1 ▸ h.anti (mul_nonneg N.cast_nonneg hs0.le) h4 hz.le
  have h7 := (h.steps_far hs0.le hy.le hz.le N h6).trans (sub_le_sub_left h6 z)
  have h8 : (N : ℝ) * (y - x) ≤ M * (z - y) := by
    have := mul_le_mul_of_nonneg_left h3 N.cast_nonneg (α := ℝ)
    have := mul_le_mul_of_nonneg_left h7 hM0.le
    linarith
  have h9 : d₁ * M ≤ (N + 1) * d₂ := by
    have := mul_le_mul_of_nonneg_right h5.le hM0.le
    calc d₁ * M ≤ (N + 1) * s * M := this
      _ = (N + 1) * (M * s) := by ring
      _ = _ := by rw [e3]
  have h10 := mul_le_mul_of_nonneg_right h9 (sub_pos.2 hxy).le
  have h11 := mul_le_mul_of_nonneg_left h8 h2.le
  linarith

/-- **the scale of an effect of time falls strictly and is convex.**

* `f`: the effect of time (implicit)
* `h`: it meets the demands

The result is the property. -/
theorem isScale : IsScale (scaleOf f) := by
  refine ⟨h.scaleOf_strictAntiOn, convexOn_of_slope_mono_adjacent (convex_Ioi 0) ?_⟩
  intro x y z hx _ hxy hyz
  have hy : 0 < y := (mem_Ioi.1 hx).trans hxy
  have hz := hy.trans hyz
  obtain ⟨d₂, h2, e2⟩ := h.reach hx hxy.le
  obtain ⟨d₁, h1, e1⟩ := h.reach hy hyz.le
  have h2' : 0 < d₂ := h2.lt_of_ne' (by rintro rfl; exact hxy.ne (e2.symm.trans (h.zero y hy.le)))
  have h3 := h.speed hx hxy hyz h1 h2' e1 e2
  have e3 := h.scaleOf_add h2 hy (e2.symm ▸ hx)
  have e4 := h.scaleOf_add h1 hz (e1.symm ▸ hy)
  rw [e2] at e3
  rw [e1] at e4
  rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz), e3, e4]
  linarith

end IsShrink

/-! ### Every scale gives an effect of time -/

/-- the effect of time that a scale gives.

* `φ`: the scale
* `d`, `u`: the wait and the distance

The result is `φ⁻¹(φ u + d)` for a positive distance `u`, and 0 else. -/
noncomputable def shrinkBy (φ : ℝ → ℝ) (d u : ℝ) : ℝ := if 0 < u then scaleInv φ (φ u + d) else 0

namespace IsScale

variable {φ : ℝ → ℝ} (h : IsScale φ)

include h

/-- **a step on the scale leads to a smaller distance, or beyond the end of the scale.**

* `φ`: the scale (implicit)
* `h`: it falls strictly and is convex
* `d`, `u`: the length of the step and the distance (implicit)
* `hd`, `hu`: the first is not negative, the second is positive

The result is one of two cases: there is a distance with the new place, and it is what is left; or
all places are smaller, and nothing is left. -/
theorem step {d u : ℝ} (hd : 0 ≤ d) (hu : 0 < u) :
    (∃ v, 0 < v ∧ v ≤ u ∧ φ v = φ u + d ∧ scaleInv φ (φ u + d) = v) ∨
      (∀ v, 0 < v → φ v < φ u + d) ∧ scaleInv φ (φ u + d) = 0 := by
  by_cases hc : ∀ v, 0 < v → φ v < φ u + d
  · exact Or.inr ⟨hc, scaleInv_beyond hc⟩
  · push Not at hc
    obtain ⟨v, hv, h1⟩ := hc
    have h2 : v ≤ u := (h.anti.le_iff_ge hu hv).1 ((le_add_of_nonneg_right hd).trans h1)
    have hφ : ContinuousOn φ (Icc v u) :=
      (h.convex.continuousOn isOpen_Ioi).mono fun w hw => hv.trans_le hw.1
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc' h2 hφ ⟨le_add_of_nonneg_right hd, h1⟩
    have hw0 := hv.trans_le hw.1
    exact Or.inl ⟨w, hw0, hw.2, e, e ▸ scaleInv_apply h.anti hw0⟩

omit h in
/-- what is left is not negative.

* `φ`: the scale
* `d`, `u`: the wait and the distance

The result is the inequality. -/
theorem shrinkBy_nonneg (φ : ℝ → ℝ) (d u : ℝ) : 0 ≤ shrinkBy φ d u := by
  unfold shrinkBy
  split_ifs
  · exact Real.sSup_nonneg fun v hv => hv.1.le
  · exact le_rfl

/-- a wait does not make a distance greater.

* `φ`: the scale (implicit)
* `h`: it falls strictly and is convex
* `d`, `u`: the wait and the distance (implicit)
* `hd`, `hu`: they are not negative

The result is the inequality. -/
theorem shrinkBy_le {d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) : shrinkBy φ d u ≤ u := by
  unfold shrinkBy
  split_ifs with h0
  · rcases h.step hd h0 with ⟨v, -, h1, -, e⟩ | ⟨-, e⟩
    · exact e.trans_le h1
    · exact e.trans_le hu
  · exact hu

/-- two distances that make the same step on the scale: the smaller one loses no more.

* `φ`: the scale (implicit)
* `h`: it falls strictly and is convex
* `d`: the length of the step (implicit)
* `hd`: it is positive
* `t`, `u`, `v`, `w`: four distances (implicit)
* `ht`: `t` is positive
* `htu`, `huv`, `htw`: `t < u ≤ v` and `t ≤ w`
* `h1`: the place of `t` is at most a step beyond that of `u`
* `h2`: the place of `w` is a step beyond that of `v`

The result is the inequality of the two losses. -/
theorem loss_le {d t u v w : ℝ} (hd : 0 < d) (ht : 0 < t) (htu : t < u) (huv : u ≤ v) (htw : t ≤ w)
    (h1 : φ t ≤ φ u + d) (h2 : φ w = φ v + d) : u - t ≤ v - w := by
  have hw := ht.trans_le htw
  have hu := ht.trans htu
  have hv := hu.trans_le huv
  have hwv : w < v := (h.anti.lt_iff_gt hv hw).1 (h2 ▸ lt_add_of_pos_right _ hd)
  have h3 := h.convex.secant_mono ht hu hv htu.ne' (htu.trans_le huv).ne' huv
  have h4 := h.convex.secant_mono hv ht hw (htu.trans_le huv).ne hwv.ne htw
  have h5 : (φ v - φ t) / (v - t) = (φ t - φ v) / (t - v) := by
    rw [← neg_sub (φ t), ← neg_sub t, neg_div_neg_eq]
  have h6 := h3.trans (h5.trans_le h4)
  rw [h2, add_sub_cancel_left, ← neg_sub v w, div_neg, ← neg_div,
    div_le_div_iff₀ (sub_pos.2 htu) (sub_pos.2 hwv)] at h6
  have h7 : -d * (v - w) ≤ (φ u - φ t) * (v - w) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_pos.2 hwv).le
  nlinarith

/-- **every scale that falls strictly and is convex gives an effect of time.**

* `φ`: the scale (implicit)
* `h`: it falls strictly and is convex

The result is that `shrinkBy φ` meets the demands. -/
theorem isShrink : IsShrink (shrinkBy φ) where
  zero u hu := by
    unfold shrinkBy
    split_ifs with h0
    · rw [add_zero, scaleInv_apply h.anti h0]
    · exact le_antisymm hu (not_lt.1 h0)
  add d e hd he u hu := by
    rcases hu.eq_or_lt with rfl | h0
    · unfold shrinkBy
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    · unfold shrinkBy
      rw [ite_eq_left h0, ite_eq_left h0]
      rcases h.step he h0 with ⟨v, hv, -, h1, e1⟩ | ⟨h1, e1⟩
      · rw [e1, ite_eq_left hv, h1, add_assoc, add_comm d e]
      · rw [e1, ite_eq_right (lt_irrefl _)]
        exact scaleInv_beyond fun v hv => (h1 v hv).trans_le (by linarith)
  mono d hd u v hu huv := by
    rcases hu.eq_or_lt with rfl | h0
    · rw [shrinkBy, ite_eq_right (lt_irrefl _)]
      exact shrinkBy_nonneg φ d v
    · have hv := h0.trans_le huv
      have h3 := (h.anti.le_iff_ge hv h0).2 huv
      rcases h.step hd h0 with ⟨w, hw, -, h1, e1⟩ | ⟨-, e1⟩
      · rcases h.step hd hv with ⟨w', hw', -, h2, e2⟩ | ⟨h2, -⟩
        · rw [shrinkBy, shrinkBy, ite_eq_left h0, ite_eq_left hv, e1, e2]
          exact (h.anti.le_iff_ge hw' hw).1 (by linarith)
        · exact absurd (h2 w hw) (not_lt.2 (by linarith))
      · rw [shrinkBy, ite_eq_left h0, e1]
        exact shrinkBy_nonneg φ d v
  slow d hd u v hu huv := by
    rcases hu.eq_or_lt with rfl | h0
    · rw [shrinkBy, ite_eq_right (lt_irrefl _), sub_zero]
      exact sub_nonneg.2 (h.shrinkBy_le hd huv)
    rcases hd.eq_or_lt with rfl | hd0
    · have hv := h0.trans_le huv
      rw [shrinkBy, shrinkBy, ite_eq_left h0, ite_eq_left hv, add_zero, add_zero,
        scaleInv_apply h.anti h0, scaleInv_apply h.anti hv, sub_self, sub_self]
    have hv := h0.trans_le huv
    have h3 := (h.anti.le_iff_ge hv h0).2 huv
    rw [shrinkBy, shrinkBy, ite_eq_left h0, ite_eq_left hv]
    rcases h.step hd hv with ⟨w', hw', -, h2, e2⟩ | ⟨-, e2⟩
    · rcases h.step hd h0 with ⟨w, hw, h4, h1, e1⟩ | ⟨h1, e1⟩
      · rw [e1, e2]
        have h5 : w ≠ u := by
          rintro rfl
          linarith
        exact h.loss_le hd0 hw (h4.lt_of_ne h5) huv ((h.anti.le_iff_ge hw' hw).1 (by linarith))
          h1.le h2
      · rw [e1, e2, sub_zero]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have ht : 0 < min ε (min (u / 2) w') := lt_min hε (lt_min (half_pos h0) hw')
        have h6 := h.loss_le hd0 ht (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
          (half_lt_self h0)) huv ((min_le_right _ _).trans (min_le_right _ _)) (h1 _ ht).le h2
        linarith [min_le_left ε (min (u / 2) w')]
    · rw [e2, sub_zero]
      have h6 := shrinkBy_nonneg φ d u
      rw [shrinkBy, ite_eq_left h0] at h6
      linarith
  rest d _ := ite_eq_right (lt_irrefl _)
  soon u hu := by
    rcases hu.eq_or_lt with rfl | h0
    · simp only [shrinkBy, lt_irrefl, ite_false]
      exact tendsto_const_nhds
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨v, hv, hvu, hv1⟩ : ∃ v, 0 < v ∧ v < u ∧ u - ε / 2 ≤ v := ⟨max (u - ε / 2) (u / 2),
      lt_max_of_lt_right (half_pos h0), max_lt (by linarith) (half_lt_self h0), le_max_left _ _⟩
    refine ⟨φ v - φ u, sub_pos.2 (h.anti hv h0 hvu), fun {d} hd hd' => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd] at hd'
    have h1 := h.shrinkBy_le hd hu
    have h2 : u - ε / 2 < shrinkBy φ d u := by
      rw [shrinkBy, ite_eq_left h0]
      rcases h.step hd h0 with ⟨w, hw, -, h3, e1⟩ | ⟨h3, -⟩
      · rw [e1]
        exact hv1.trans_lt ((h.anti.lt_iff_gt hw hv).1 (by linarith))
      · exact absurd (h3 _ hv) (not_lt.2 (by linarith))
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
    linarith
  strict d hd u hu := by
    rw [shrinkBy, ite_eq_left hu]
    rcases h.step hd.le hu with ⟨w, hw, -, h3, e1⟩ | ⟨-, e1⟩
    · rw [e1]
      exact (h.anti.lt_iff_gt hu hw).1 (by linarith)
    · rw [e1]
      exact hu

end IsScale

/-- two effects of time that agree on all waits and distances from 0 on meet the demands together.

* `f`, `f'`: the two effects (implicit)
* `h`: the first meets the demands
* `he`: they agree where neither the wait nor the distance is negative

The result is that the second meets the demands. -/
theorem IsShrink.congr {f f' : ℝ → ℝ → ℝ} (h : IsShrink f)
    (he : ∀ d, 0 ≤ d → ∀ u, 0 ≤ u → f' d u = f d u) : IsShrink f' where
  zero u hu := (he 0 le_rfl u hu).trans (h.zero u hu)
  add d e hd he' u hu := by
    rw [he _ (add_nonneg hd he') u hu, he e he' u hu, he d hd _ (h.mem he' hu).1]
    exact h.add d e hd he' u hu
  mono d hd u v hu huv := by
    rw [he d hd u hu, he d hd v (hu.trans huv)]
    exact h.mono d hd u v hu huv
  slow d hd u v hu huv := by
    rw [he d hd u hu, he d hd v (hu.trans huv)]
    exact h.slow d hd u v hu huv
  rest d hd := (he d hd 0 le_rfl).trans (h.rest d hd)
  soon u hu := (h.soon u hu).congr' (eventually_mem_nhdsWithin.mono fun d hd => (he d hd u hu).symm)
  strict d hd u hu := (he d hd.le u hu.le).trans_lt (h.strict d hd u hu)

/-- **the effects of time on distances are exactly the steps on convex scales.**

* `f`: what a wait leaves of a distance

The result is the equivalence: `f` meets the demands of `IsShrink` if and only if there is a scale
`φ` that falls strictly and is convex, such that `f d u = φ⁻¹(φ u + d)` for all waits `d ≥ 0` and
all distances `u > 0` (with 0 where the scale ends before), and nothing is left of nothing. -/
theorem isShrink_iff (f : ℝ → ℝ → ℝ) : IsShrink f ↔ ∃ φ, IsScale φ ∧ ∀ d, 0 ≤ d →
    f d 0 = 0 ∧ ∀ u, 0 < u → f d u = scaleInv φ (φ u + d) := by
  constructor
  · exact fun h => ⟨scaleOf f, h.isScale, fun d hd =>
      ⟨h.rest d hd, fun u hu => h.eq_scaleInv hd hu⟩⟩
  · rintro ⟨φ, hφ, h⟩
    refine hφ.isShrink.congr fun d hd u hu => ?_
    unfold shrinkBy
    split_ifs with h0
    · exact (h d hd).2 u h0
    · rw [le_antisymm (not_lt.1 h0) hu]
      exact (h d hd).1

/-- **the scale is fixed up to a constant.**

* `φ`, `φ'`: two scales (implicit)
* `h`, `h'`: both fall strictly and are convex
* `he`: they give the same effect of time

The result is a number by which the second is greater than the first at every positive distance. -/
theorem scale_unique {φ φ' : ℝ → ℝ} (h : IsScale φ) (h' : IsScale φ')
    (he : ∀ d, 0 ≤ d → ∀ u, 0 < u → scaleInv φ' (φ' u + d) = scaleInv φ (φ u + d)) :
    ∃ c, ∀ u, 0 < u → φ' u = φ u + c := by
  have key : ∀ v u, 0 < v → v ≤ u → φ' v - φ' u = φ v - φ u := fun v u hv hvu => by
    have hu := hv.trans_le hvu
    have h1 : 0 ≤ φ v - φ u := sub_nonneg.2 ((h.anti.le_iff_ge hu hv).2 hvu)
    have h2 := he _ h1 u hu
    rw [add_sub_cancel, scaleInv_apply h.anti hv] at h2
    rcases h'.step h1 hu with ⟨w, _, -, h3, e⟩ | ⟨-, e⟩
    · have h4 : w = v := e.symm.trans h2
      rw [h4] at h3
      linarith
    · exact absurd (h2.symm.trans e) hv.ne'
  refine ⟨φ' 1 - φ 1, fun u hu => ?_⟩
  rcases le_total u 1 with h1 | h1
  · linarith [key u 1 hu h1]
  · linarith [key 1 u one_pos h1]

end WholeLow

end SafeAgents
