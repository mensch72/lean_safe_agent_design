import Trial.Power.VersionsWeakMonoKinds

/-!
# What a wait does to a distance, if times are real numbers

If more power is only never worse, long-term power may read the worst or the best end of a move.
Then the axioms leave the effect of time open (`IsPull`): during the wait `d` the distance `u`
between the later value and the present power becomes `g d u`. This file looks at one side, the
distances from 0 on, with real waits.

* `IsShrink f`: the demands on one side. Two waits in a row have their effects in a row, a greater
  distance stays the greater one, the difference between two distances does not grow, short waits
  have small effects, and every wait makes every positive distance smaller.
* **`IsShrink.eq_scaleInv`**: Then there is a scale `φ` for distances on which every wait `d` is a
  step of the length `d`: `f d u = φ⁻¹(φ u + d)`, and 0 if the scale ends before.
* `IsShrink.scaleOf_strictAntiOn`: The scale falls strictly.

That the scale is convex, that it is fixed up to a constant, and that each convex scale gives such
an effect of time is shown in `Trial/Power/VersionsTimeFlowScale.lean`. Both sides together, the
rules for long-term power, and examples are in `Trial/Power/VersionsTimeFlowEnds.lean`.
-/

namespace SafeAgents

namespace WholeLow

open Set Filter Topology

/-- **an effect of time on distances from 0 on**, with real waits, in which every wait makes every
positive distance smaller.

* `f`: the effect; `f d u` is what the wait `d` leaves of the distance `u`

The result is a proposition, the conjunction of the fields. -/
structure IsShrink (f : ℝ → ℝ → ℝ) : Prop where
  /-- no wait, no effect -/
  zero : ∀ u, 0 ≤ u → f 0 u = u
  /-- two waits in a row have their effects in a row -/
  add : ∀ d e, 0 ≤ d → 0 ≤ e → ∀ u, 0 ≤ u → f (d + e) u = f d (f e u)
  /-- a greater distance does not become the smaller one -/
  mono : ∀ d, 0 ≤ d → ∀ u v, 0 ≤ u → u ≤ v → f d u ≤ f d v
  /-- the difference between two distances does not grow -/
  slow : ∀ d, 0 ≤ d → ∀ u v, 0 ≤ u → u ≤ v → u - f d u ≤ v - f d v
  /-- no distance stays no distance -/
  rest : ∀ d, 0 ≤ d → f d 0 = 0
  /-- short waits have small effects -/
  soon : ∀ u, 0 ≤ u → Tendsto (fun d => f d u) (𝓝[≥] 0) (𝓝 u)
  /-- every wait makes every positive distance smaller -/
  strict : ∀ d, 0 < d → ∀ u, 0 < u → f d u < u

namespace IsShrink

variable {f : ℝ → ℝ → ℝ} (h : IsShrink f)

include h

/-- a distance stays at least 0, and it does not grow.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `d`, `u`: the wait and the distance (implicit)
* `hd`, `hu`: they are not negative

The result is the pair of inequalities. -/
theorem mem {d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) : 0 ≤ f d u ∧ f d u ≤ u := by
  have h1 := h.mono d hd 0 u le_rfl hu
  have h2 := h.slow d hd 0 u le_rfl hu
  rw [h.rest d hd] at h1 h2
  exact ⟨h1, by linarith⟩

/-- as long as a distance is left, a longer wait leaves less of it.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `d`, `e`: two waits (implicit)
* `hd`: it is not negative
* `hde`: `d < e`
* `u`: the distance (implicit)
* `hu`: it is not negative
* `hf`: something is left of it after `d`

The result is the strict inequality. -/
theorem falls {d e u : ℝ} (hd : 0 ≤ d) (hde : d < e) (hu : 0 ≤ u) (hf : 0 < f d u) :
    f e u < f d u := by
  have e1 := h.add (e - d) d (sub_pos.2 hde).le hd u hu
  rw [sub_add_cancel] at e1
  rw [e1]
  exact h.strict _ (sub_pos.2 hde) _ hf

/-- a longer wait does not leave more.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `d`, `e`: two waits (implicit)
* `hd`: it is not negative
* `hde`: `d ≤ e`
* `u`: the distance (implicit)
* `hu`: it is not negative

The result is the inequality. -/
theorem anti {d e u : ℝ} (hd : 0 ≤ d) (hde : d ≤ e) (hu : 0 ≤ u) : f e u ≤ f d u := by
  have e1 := h.add (e - d) d (sub_nonneg.2 hde) hd u hu
  rw [sub_add_cancel] at e1
  rw [e1]
  exact (h.mem (sub_nonneg.2 hde) (h.mem hd hu).1).2

/-- **a distance shrinks below every bound.** For what is left in the end would be a distance that
does not shrink any more.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `u`: the distance (implicit)
* `hu`: it is not negative
* `v`: the bound (implicit)
* `hv`: it is positive

The result is a wait that leaves less than `v`. -/
theorem small {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : ∃ d, 0 ≤ d ∧ f d u < v := by
  by_contra hc
  have hc' : ∀ d, 0 ≤ d → v ≤ f d u := fun d hd => not_lt.1 fun h1 => hc ⟨d, hd, h1⟩
  set S : Set ℝ := {w | ∃ d, 0 ≤ d ∧ f d u = w}
  have hS : S.Nonempty := ⟨f 0 u, 0, le_rfl, rfl⟩
  have hb : ∀ w ∈ S, v ≤ w := by
    rintro w ⟨d, hd, rfl⟩
    exact hc' d hd
  have hl : v ≤ sInf S := le_csInf hS hb
  have h1 := h.strict 1 one_pos _ (hv.trans_le hl)
  obtain ⟨w, ⟨d, hd, rfl⟩, hw⟩ := exists_lt_of_csInf_lt hS
    (show sInf S < sInf S + (sInf S - f 1 (sInf S)) by linarith)
  have h2 : sInf S ≤ f 1 (f d u) :=
    csInf_le ⟨v, hb⟩ ⟨1 + d, by linarith, h.add 1 d zero_le_one hd u hu⟩
  have h3 := h.slow 1 zero_le_one _ _ (hv.le.trans hl) (csInf_le ⟨v, hb⟩ ⟨d, hd, rfl⟩)
  linarith

/-- a wait changes what is left at most by what it would do to the distance itself.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `d`, `e`, `u`: two waits and a distance (implicit)
* `hd`, `he`, `hu`: they are not negative

The result is the bound of the distance between what is left after `d` and after `d + e`. -/
theorem gap {d e u : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hu : 0 ≤ u) :
    |f (d + e) u - f d u| ≤ |f e u - u| := by
  obtain ⟨h1, h2⟩ := h.mem he hu
  have h3 := h.mono d hd _ _ h1 h2
  have h4 := h.slow d hd _ _ h1 h2
  rw [h.add d e hd he u hu, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 h2)]
  linarith

/-- what is left of a distance is a continuous function of the wait.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `u`: the distance (implicit)
* `hu`: it is not negative

The result is the continuity on the waits from 0 on. -/
theorem continuousOn {u : ℝ} (hu : 0 ≤ u) : ContinuousOn (fun d => f d u) (Ici 0) := by
  intro d hd
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 (h.soon u hu) ε hε
  refine ⟨δ, hδ, fun e he hde => ?_⟩
  rw [Real.dist_eq] at hde ⊢
  rcases le_total d e with hle | hle
  · have h2 := h1 (x := e - d) (sub_nonneg.2 hle) (by rwa [Real.dist_eq, sub_zero])
    have h3 := h.gap hd (sub_nonneg.2 hle) hu
    rw [add_sub_cancel] at h3
    exact h3.trans_lt h2
  · have h2 := h1 (x := d - e) (sub_nonneg.2 hle) (by rwa [Real.dist_eq, sub_zero, abs_sub_comm])
    have h3 := h.gap he (sub_nonneg.2 hle) hu
    rw [add_sub_cancel, abs_sub_comm] at h3
    exact h3.trans_lt h2

/-- **every smaller distance is reached.**

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `u`, `v`: two distances (implicit)
* `hv`: `v` is positive
* `hvu`: it is not greater than `u`

The result is a wait after which `u` has become `v`. -/
theorem reach {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) : ∃ d, 0 ≤ d ∧ f d u = v := by
  have hu := hv.le.trans hvu
  obtain ⟨D, hD, h1⟩ := h.small hu hv
  obtain ⟨d, hd, h2⟩ := intermediate_value_Icc' hD
    ((h.continuousOn hu).mono Icc_subset_Ici_self) ⟨h1.le, hvu.trans (h.zero u hu).symm.le⟩
  exact ⟨d, hd.1, h2⟩

end IsShrink

/-! ### The scale -/

/-- the time in which a distance becomes a smaller one.

* `f`: the effect of time
* `u`, `v`: the distance now, and the smaller one

The result is the first time at which no more than `v` is left of `u`. -/
noncomputable def shrinkTime (f : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := sInf {d | 0 ≤ d ∧ f d u ≤ v}

/-- **the scale of an effect of time**: the time that it takes from the distance 1 to the given
distance. For distances above 1 this is minus the time that it takes from there to 1.

* `f`: the effect of time
* `u`: the distance

The result is the place of `u` on the scale. -/
noncomputable def scaleOf (f : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 1 then shrinkTime f 1 u else -shrinkTime f u 1

/-- **back from a place on the scale to the distance.**

* `φ`: the scale
* `c`: a place

The result is the greatest distance whose place is at least `c`. If all places are below `c`, it
is 0: the distance has shrunk to nothing. -/
noncomputable def scaleInv (φ : ℝ → ℝ) (c : ℝ) : ℝ := sSup {v | 0 < v ∧ c ≤ φ v}

/-- the way back from the place of a distance leads to this distance.

* `φ`: the scale (implicit)
* `h`: it falls strictly
* `v`: the distance (implicit)
* `hv`: it is positive

The result is the equation. -/
theorem scaleInv_apply {φ : ℝ → ℝ} (h : StrictAntiOn φ (Ioi 0)) {v : ℝ} (hv : 0 < v) :
    scaleInv φ (φ v) = v :=
  IsGreatest.csSup_eq ⟨⟨hv, le_rfl⟩, fun _ hw => (h.le_iff_ge hv hw.1).1 hw.2⟩

/-- a place beyond all distances stands for the distance 0.

* `φ`: the scale (implicit)
* `c`: the place (implicit)
* `h`: all positive distances have smaller places

The result is the equation. -/
theorem scaleInv_beyond {φ : ℝ → ℝ} {c : ℝ} (h : ∀ v, 0 < v → φ v < c) : scaleInv φ c = 0 := by
  have e : {v | 0 < v ∧ c ≤ φ v} = ∅ :=
    eq_empty_of_forall_notMem fun v hv => not_lt.2 hv.2 (h v hv.1)
  rw [scaleInv, e, Real.sSup_empty]

namespace IsShrink

variable {f : ℝ → ℝ → ℝ} (h : IsShrink f)

include h

/-- the time from a distance to what a wait leaves of it is this wait.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `d`, `u`: the wait and the distance (implicit)
* `hd`, `hu`: they are not negative
* `hf`: something is left

The result is the equation. -/
theorem shrinkTime_eq {d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hf : 0 < f d u) :
    shrinkTime f u (f d u) = d := by
  refine IsLeast.csInf_eq ⟨⟨hd, le_rfl⟩, fun e he => not_lt.1 fun hed => ?_⟩
  exact not_lt.2 he.2 (h.falls he.1 hed hu (hf.trans_le (h.anti he.1 hed.le hu)))

/-- **on the scale every wait is a step of its own length.**

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `d`, `u`: the wait and the distance (implicit)
* `hd`, `hu`: the first is not negative, the second is positive
* `hf`: something is left

The result is the equation. -/
theorem scaleOf_add {d u : ℝ} (hd : 0 ≤ d) (hu : 0 < u) (hf : 0 < f d u) :
    scaleOf f (f d u) = scaleOf f u + d := by
  have hle := (h.mem hd hu.le).2
  rcases le_or_gt u 1 with h1 | h1
  · obtain ⟨t, ht, rfl⟩ := h.reach hu h1
    have e := h.add d t hd ht 1 zero_le_one
    rw [scaleOf, scaleOf, ite_eq_left (hle.trans h1), ite_eq_left h1,
      h.shrinkTime_eq ht zero_le_one hu, ← e,
      h.shrinkTime_eq (add_nonneg hd ht) zero_le_one (e ▸ hf), add_comm]
  · obtain ⟨t, ht, e1⟩ := h.reach one_pos h1.le
    have e2 : scaleOf f u = -t := by
      rw [scaleOf, ite_eq_right (not_le.2 h1)]
      have := h.shrinkTime_eq ht hu.le (e1.symm ▸ one_pos)
      rw [e1] at this
      rw [this]
    rcases le_or_gt (f d u) 1 with h2 | h2
    · have h3 : t ≤ d := not_lt.1 fun h3 => not_lt.2 h2 (e1 ▸ h.falls hd h3 hu.le hf)
      have e := h.add (d - t) t (sub_nonneg.2 h3) ht u hu.le
      rw [sub_add_cancel, e1] at e
      rw [scaleOf, ite_eq_left h2, e, h.shrinkTime_eq (sub_nonneg.2 h3) zero_le_one (e ▸ hf), e2]
      ring
    · have h3 : d ≤ t := not_lt.1 fun h3 => not_le.2 h2 (e1 ▸ h.anti ht h3.le hu.le)
      have e := h.add (t - d) d (sub_nonneg.2 h3) hd u hu.le
      rw [sub_add_cancel, e1] at e
      have e3 := h.shrinkTime_eq (sub_nonneg.2 h3) hf.le (e ▸ one_pos)
      rw [← e] at e3
      rw [scaleOf, ite_eq_right (not_le.2 h2), e3, e2]
      ring

/-- the scale falls strictly.

* `f`: the effect of time (implicit)
* `h`: it meets the demands

The result is the property, on the positive distances. -/
theorem scaleOf_strictAntiOn : StrictAntiOn (scaleOf f) (Ioi 0) := by
  intro v hv u _ hvu
  obtain ⟨d, hd, rfl⟩ := h.reach hv hvu.le
  have hu : 0 < u := (mem_Ioi.1 hv).trans hvu
  have h1 : d ≠ 0 := by
    rintro rfl
    exact hvu.ne (h.zero u hu.le)
  rw [h.scaleOf_add hd hu hv]
  exact lt_add_of_pos_right _ (hd.lt_of_ne' h1)

/-- **every effect of time is given by its scale**: `f d u = φ⁻¹(φ u + d)`, and 0 where the scale
ends before.

* `f`: the effect of time (implicit)
* `h`: it meets the demands
* `d`, `u`: the wait and the distance (implicit)
* `hd`, `hu`: the first is not negative, the second is positive

The result is the equation. -/
theorem eq_scaleInv {d u : ℝ} (hd : 0 ≤ d) (hu : 0 < u) :
    f d u = scaleInv (scaleOf f) (scaleOf f u + d) := by
  have ha := h.scaleOf_strictAntiOn
  rcases (h.mem hd hu.le).1.eq_or_lt with h0 | h0
  · refine h0.symm.trans (scaleInv_beyond fun v hv => ?_).symm
    rcases le_or_gt u v with h1 | h1
    · have h2 : d ≠ 0 := by
        rintro rfl
        exact hu.ne (h0.trans (h.zero u hu.le))
      exact ((ha.le_iff_ge hv hu).2 h1).trans_lt (lt_add_of_pos_right _ (hd.lt_of_ne' h2))
    · obtain ⟨e, he, rfl⟩ := h.reach hv h1.le
      rw [h.scaleOf_add he hu hv]
      refine add_lt_add_right (not_le.1 fun h2 => ?_) _
      exact not_le.2 hv ((h.anti hd h2 hu.le).trans h0.symm.le)
  · rw [← h.scaleOf_add hd hu h0, scaleInv_apply ha h0]

end IsShrink

end WholeLow

end SafeAgents
