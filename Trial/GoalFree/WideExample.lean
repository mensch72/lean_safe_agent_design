import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Trial.GoalFree.WideForm

/-!
# Power without goals: placing a marker on a line (trial, for review)

An example with infinitely many outcomes. A human puts a marker on a line of length `L`. The plan
names the place, and the marker lands somewhere in an interval of length `ε`, with the same density
everywhere in it (`marker L ε`). The volume of a set of places is its length.

* `power_marker`: the power is `log₂ (1/ε) + (1/ζ) log₂ L`. To halve the error gives one bit, to
  double the length of the line gives `1/ζ` bits.
* `power_markerAny`: without a bound on the precision the power is `∞`.

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set

open scoped ENNReal

namespace GoalFree

/-- **The interval in which the marker lands**: of length `ε`, inside the line from `0` to `L`, and
beginning at the place that the plan names, or as near to it as possible.

* `L`: the length of the line
* `ε`: the length of the interval
* `a`: the place that the plan names

The result is a set of reals. -/
def markerRange (L ε a : ℝ) : Set ℝ := Icc (max 0 (min a (L - ε))) (max 0 (min a (L - ε)) + ε)

/-- **The law of the place at which the marker lands, together with the time 0.**

* `L`: the length of the line
* `ε`: the length of the interval in which the marker lands
* `a`: the place that the plan names

The result is a measure on the pairs of a place and a time. -/
noncomputable def markerLaw (L ε a : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal ε⁻¹ • volume.restrict (markerRange L ε a)).map fun y => (y, (0 : ℝ))

/-- **Placing a marker with an error `ε`**: it lands in `markerRange L ε a`, with the same density
everywhere in it, and at once.

* `L`: the length of the line
* `ε`: the error, the length of the interval in which the marker lands

The result is a wide prospect; its outcomes and its plans are the reals, and its volume is the
length, taken inside the line. -/
noncomputable def marker (L ε : ℝ) : WideProspect where
  Out := ℝ
  Opt := ℝ
  law := markerLaw L ε
  vol := volume.restrict (Icc 0 L)

/-- **Placing a marker with any error that one likes**: a plan names the place and a number `n`, and
the error is `L/(n + 1)`.

* `L`: the length of the line

The result is a wide prospect with the outcomes and the volume of `marker`. -/
noncomputable def markerAny (L : ℝ) : WideProspect where
  Out := ℝ
  Opt := ℝ × ℕ
  law := fun p => markerLaw L (L / (p.2 + 1)) p.1
  vol := volume.restrict (Icc 0 L)

variable {L ε ζ r : ℝ}

/-- the marker lands on the line.

* `hL`: `ε ≤ L`
* `L`: the length of the line (implicit), with `hL`: it is at least the error
* `ε`: the error (implicit)
* `a`: the place that the plan names

The result is the inclusion. -/
theorem markerRange_subset (hL : ε ≤ L) (a : ℝ) : markerRange L ε a ⊆ Icc 0 L := by
  refine Icc_subset_Icc (le_max_left _ _) ?_
  have : max 0 (min a (L - ε)) ≤ L - ε := max_le (sub_nonneg.2 hL) (min_le_right _ _)
  linarith

/-- the length of the interval in which the marker lands.

* `L`: the length of the line
* `ε`: the error
* `a`: the place that the plan names

The result is the equation. -/
theorem volume_markerRange (L ε a : ℝ) : volume (markerRange L ε a) = ENNReal.ofReal ε := by
  unfold markerRange
  rw [Real.volume_Icc, add_sub_cancel_left]

/-- the chance that the marker lands in a set.

* `hB`: `MeasurableSet B`
* `L`: the length of the line
* `ε`: the error
* `a`: the place that the plan names
* `B`: the set (implicit), with `hB`: it is measurable

The result is the equation. -/
theorem markerLaw_prod (L ε a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    markerLaw L ε a (B ×ˢ univ) = ENNReal.ofReal ε⁻¹ * volume (B ∩ markerRange L ε a) := by
  unfold markerLaw
  rw [Measure.map_apply measurable_prodMk_right (hB.prod MeasurableSet.univ)]
  have : (fun y : ℝ => (y, (0 : ℝ))) ⁻¹' (B ×ˢ univ) = B := by ext y; simp
  rw [this, _root_.smul_apply, Measure.restrict_apply hB, smul_eq_mul]

/-- the marker always lands somewhere.

* `hε`: `0 < ε`
* `ε`: the error (implicit), with `hε`: it is positive
* `L`: the length of the line
* `a`: the place that the plan names

The result is the equation with the total mass 1. -/
theorem markerLaw_univ (hε : 0 < ε) (L a : ℝ) : markerLaw L ε a univ = 1 := by
  rw [← univ_prod_univ, markerLaw_prod L ε a MeasurableSet.univ, univ_inter, volume_markerRange,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hε.le), inv_mul_cancel₀ hε.ne', ENNReal.ofReal_one]

/-- the marker does not land before now.

* `L`: the length of the line
* `ε`: the error
* `a`: the place that the plan names

The result is the equation with the mass 0. -/
theorem markerLaw_later (L ε a : ℝ) : markerLaw L ε a (univ ×ˢ Iio 0) = 0 := by
  unfold markerLaw
  rw [Measure.map_apply measurable_prodMk_right (MeasurableSet.univ.prod measurableSet_Iio)]
  have : (fun y : ℝ => (y, (0 : ℝ))) ⁻¹' (univ ×ˢ Iio 0) = ∅ := by ext y; simp
  rw [this, measure_empty]

/-- the marker has no chance to land in a set of length 0.

* `hL`, `hB`, `h0`: `ε ≤ L`; `MeasurableSet B`; `(MeasureTheory.volume.restrict (Set.Icc 0 L)) B =
  0`
* `L`: the length of the line (implicit), with `hL`: it is at least the error
* `ε`: the error (implicit)
* `a`: the place that the plan names
* `B`: the set (implicit), with `hB`: it is measurable, and `h0`: its part on the line has the
  length 0

The result is the equation with the mass 0. -/
theorem markerLaw_null (hL : ε ≤ L) (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : volume.restrict (Icc 0 L) B = 0) : markerLaw L ε a (B ×ˢ univ) = 0 := by
  rw [Measure.restrict_apply hB] at h0
  rw [markerLaw_prod L ε a hB,
    measure_mono_null (inter_subset_inter_right B (markerRange_subset hL a)) h0, mul_zero]

/-- the discounted law of the place; since the marker lands at once, nothing is discounted.

* `L`: the length of the line
* `ε`: the error
* `r`: the rate
* `a`: the place that the plan names

The result is the equation between measures. -/
theorem markerLaw_disc (L ε r a : ℝ) :
    ((markerLaw L ε a).withDensity fun p => ENNReal.ofReal (Real.exp (-(r * p.2)))).map Prod.fst =
      ENNReal.ofReal ε⁻¹ • volume.restrict (markerRange L ε a) := by
  refine Measure.ext fun B hB => ?_
  have hm : Measurable fun y : ℝ => (y, (0 : ℝ)) := measurable_prodMk_right
  rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB), markerLaw,
    setLIntegral_map (measurable_fst hB) (by fun_prop) hm]
  have h1 : (fun y : ℝ => (y, (0 : ℝ))) ⁻¹' (Prod.fst ⁻¹' B) = B := rfl
  simp only [h1, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  exact setLIntegral_one B

/-- the example has the laws of a wide prospect.

* `hε`, `hL`: `0 < ε`; `ε ≤ L`
* `ε`: the error (implicit), with `hε`: it is positive
* `L`: the length of the line (implicit), with `hL`: it is at least the error

The result is the conjunction of the laws. -/
theorem ok_marker (hε : 0 < ε) (hL : ε ≤ L) : (marker L ε).Ok where
  mass := fun a => (markerLaw_univ hε L a).le
  later := fun a => markerLaw_later L ε a
  sigma := inferInstanceAs (SigmaFinite (volume.restrict (Icc (0 : ℝ) L)))
  null := fun a _ hB h0 => markerLaw_null hL a hB h0
  some := ⟨(0 : ℝ), fun h => one_ne_zero ((markerLaw_univ hε L 0).symm.trans
    (congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) h))⟩

/-- the example with any precision has the laws of a wide prospect.

* `hL`: `0 < L`
* `L`: the length of the line (implicit), with `hL`: it is positive

The result is the conjunction of the laws. -/
theorem ok_markerAny (hL : 0 < L) : (markerAny L).Ok where
  mass := fun p => (markerLaw_univ (div_pos hL (by positivity)) L p.1).le
  later := fun p => markerLaw_later L _ p.1
  sigma := inferInstanceAs (SigmaFinite (volume.restrict (Icc (0 : ℝ) L)))
  null := fun p _ hB h0 => markerLaw_null (div_le_self hL.le (by simp)) p.1 hB h0
  some := ⟨((0 : ℝ), 0), fun h => one_ne_zero
    ((markerLaw_univ (div_pos hL (by positivity)) L 0).symm.trans
      (congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) h))⟩

/-- a measure that lies above the laws of the place under all plans lies above the measure with the
density `1/ε` on the whole line.

* `hε`: `0 < ε`
* `h`: `∀ (a : ℝ), ENNReal.ofReal ε⁻¹ • MeasureTheory.volume.restrict (GoalFree.markerRange L ε a) ≤
  m`
* `ε`: the error (implicit), with `hε`: it is positive
* `L`: the length of the line (implicit)
* `m`: the measure (implicit), with `h`: it lies above the law under each plan

The result is the inequality between measures. -/
theorem le_iSup_marker (hε : 0 < ε) {m : Measure ℝ}
    (h : ∀ a, ENNReal.ofReal ε⁻¹ • volume.restrict (markerRange L ε a) ≤ m) :
    ENNReal.ofReal ε⁻¹ • volume.restrict (Icc 0 L) ≤ m := by
  have hms : ∀ a, MeasurableSet (markerRange L ε a) := fun a => measurableSet_Icc
  have h1 : ∀ s : Set ℝ, MeasurableSet s → ENNReal.ofReal ε⁻¹ • volume.restrict s =
      volume.withDensity (s.indicator fun _ => ENNReal.ofReal ε⁻¹) := fun s hs => by
    rw [withDensity_indicator hs, withDensity_const]
  have h2 := withDensity_iSup_le (v := volume) (m := m)
    (f := fun n : ℕ => (markerRange L ε (n * ε)).indicator fun _ => ENNReal.ofReal ε⁻¹)
    (fun n => measurable_const.indicator (hms _)) fun n => by rw [← h1 _ (hms _)]; exact h _
  refine le_trans ?_ h2
  rw [h1 _ measurableSet_Icc]
  refine withDensity_mono (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Icc 0 L
  · refine le_trans ?_ (le_iSup _ ⌊y / ε⌋₊)
    have h3 : (⌊y / ε⌋₊ : ℝ) * ε ≤ y :=
      (le_div_iff₀ hε).1 (Nat.floor_le (div_nonneg hy.1 hε.le))
    have h4 : y < (⌊y / ε⌋₊ + 1) * ε := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one _)
    have h5 : y ∈ markerRange L ε (⌊y / ε⌋₊ * ε) := by
      refine ⟨max_le hy.1 ((min_le_left _ _).trans h3), ?_⟩
      have h6 : min ((⌊y / ε⌋₊ : ℝ) * ε) (L - ε) ≤ max 0 (min (⌊y / ε⌋₊ * ε) (L - ε)) :=
        le_max_right _ _
      rcases min_cases ((⌊y / ε⌋₊ : ℝ) * ε) (L - ε) with ⟨e, -⟩ | ⟨e, -⟩
      · linarith [e.symm.le.trans h6]
      · linarith [e.symm.le.trans h6, hy.2]
    rw [indicator_of_mem hy, indicator_of_mem h5]
  · rw [indicator_of_notMem hy]
    exact zero_le

/-- the least measure above the discounted laws of all plans has the density `1/ε` on the line.

* `hε`, `hL`: `0 < ε`; `ε ≤ L`
* `ε`: the error (implicit), with `hε`: it is positive
* `L`: the length of the line (implicit), with `hL`: it is at least the error
* `r`: the rate

The result is the equation between measures. -/
theorem top_marker (hε : 0 < ε) (hL : ε ≤ L) (r : ℝ) : (marker L ε).top r =
    (marker L ε).vol.withDensity fun _ => ENNReal.ofReal ε⁻¹ := by
  have h0 : (marker L ε).vol.withDensity (fun _ => ENNReal.ofReal ε⁻¹) =
      ENNReal.ofReal ε⁻¹ • (marker L ε).vol := withDensity_const _
  rw [h0]
  refine le_antisymm (iSup_le fun a => ?_) ?_
  · refine (le_of_eq (markerLaw_disc L ε r a)).trans ?_
    refine Measure.le_iff.2 fun B _ => ?_
    exact mul_le_mul' le_rfl (Measure.restrict_mono (markerRange_subset hL a) le_rfl B)
  · refine le_iSup_marker hε fun a => ?_
    refine (le_of_eq (markerLaw_disc L ε r a).symm).trans ?_
    exact le_iSup (fun a => (marker L ε).disc r a) a

/-- the count of the example is `(1/ε)^ζ L`.

* `hε`, `hL`, `hζ`: `0 < ε`; `ε ≤ L`; `0 ≤ ζ`
* `ε`: the error (implicit), with `hε`: it is positive
* `L`: the length of the line (implicit), with `hL`: it is at least the error
* `ζ`: the exponent (implicit), with `hζ`: it is not negative
* `r`: the rate

The result is the equation. -/
theorem value_marker (hε : 0 < ε) (hL : ε ≤ L) (hζ : 0 ≤ ζ) (r : ℝ) :
    wideValue ζ r (marker L ε) = ENNReal.ofReal (ε⁻¹ ^ ζ * L) := by
  have := (ok_marker hε hL).sigma
  have hL0 : 0 ≤ L := hε.le.trans hL
  unfold wideValue
  rw [top_marker hε hL r]
  have h1 := Measure.rnDeriv_withDensity (marker L ε).vol
    (measurable_const (a := ENNReal.ofReal ε⁻¹))
  rw [lintegral_congr_ae (h1.mono fun y hy => by rw [hy]), lintegral_const,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hε.le) hζ,
    ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.2 hε.le) _)]
  congr 1
  show volume.restrict (Icc 0 L) univ = _
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

/-- **The power to place a marker with the error `ε` on a line of length `L` is `log₂ (1/ε) + (1/ζ)
log₂ L`.**

* `hε`, `hL`, `hζ`: `0 < ε`; `ε ≤ L`; `0 < ζ`
* `ε`: the error (implicit), with `hε`: it is positive
* `L`: the length of the line (implicit), with `hL`: it is at least the error
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate

The result is the equation. -/
theorem power_marker (hε : 0 < ε) (hL : ε ≤ L) (hζ : 0 < ζ) (r : ℝ) :
    widePower ζ r (marker L ε) =
      ((Real.logb 2 (1 / ε) + 1 / ζ * Real.logb 2 L : ℝ) : EReal) := by
  have hL0 : 0 < L := hε.trans_le hL
  have hp : 0 < ε⁻¹ ^ ζ := Real.rpow_pos_of_pos (inv_pos.2 hε) _
  unfold widePower
  rw [value_marker hε hL hζ.le, ENNReal.log_ofReal_of_pos (mul_pos hp hL0), ← EReal.coe_mul]
  congr 1
  rw [Real.log_mul hp.ne' hL0.ne', Real.log_rpow (inv_pos.2 hε), one_div ε]
  unfold Real.logb
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

/-! ### Any precision -/

/-- **Without a bound on the precision the power is infinite.**

* `hL`, `hζ`, `hr`: `0 < L`; `1 ≤ ζ`; `0 ≤ r`
* `L`: the length of the line (implicit), with `hL`: it is positive
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the equation. -/
theorem power_markerAny (hL : 0 < L) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    widePower ζ r (markerAny L) = ⊤ := by
  have hζ0 : 0 < ζ := one_pos.trans_le hζ
  have hO := ok_markerAny hL
  -- the count is at least that of each precision
  have h1 : ∀ n : ℕ, ENNReal.ofReal ((L / (n + 1))⁻¹ ^ ζ * L) ≤ wideValue ζ r (markerAny L) := by
    intro n
    have hε : 0 < L / ((n : ℝ) + 1) := div_pos hL (by positivity)
    have hεL : L / ((n : ℝ) + 1) ≤ L := div_le_self hL.le (by simp)
    rw [← value_marker hε hεL hζ0.le r, (ok_marker hε hεL).value_eq_cells hζ hr,
      hO.value_eq_cells hζ hr]
    refine iSup₂_mono fun T _ => Finset.sum_le_sum fun B _ => mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow ?_ hζ0.le)
    exact iSup_le fun a => le_iSup (fun p => (markerAny L).disc r p B) (a, n)
  have h3 : (fun n : ℕ => (L / ((n : ℝ) + 1))⁻¹) = fun n : ℕ => ((n : ℝ) + 1) / L := by
    funext n; rw [inv_div]
  have h4 : Filter.Tendsto (fun n : ℕ => (L / ((n : ℝ) + 1))⁻¹) Filter.atTop Filter.atTop := by
    rw [h3]
    exact (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const hL
  have h5 : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((L / ((n : ℝ) + 1))⁻¹ ^ ζ * L))
      Filter.atTop (nhds ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp
      (((tendsto_rpow_atTop hζ0).comp h4).atTop_mul_const hL)
  have h2 : wideValue ζ r (markerAny L) = ∞ := top_le_iff.1 (le_of_tendsto' h5 h1)
  unfold widePower
  rw [h2, ENNReal.log_top]
  exact EReal.coe_mul_top_of_pos (one_div_pos.2 (mul_pos hζ0 (Real.log_pos one_lt_two)))

end GoalFree

end SafeAgents
