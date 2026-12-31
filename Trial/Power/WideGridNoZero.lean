import Trial.Power.WideError

/-!
# Grid error without zero-uniformity

`WideModel.VariesNoZero` is `WideModel.Varies` without the field `land`.
At `ζ = 1`, with one way to aim, averaging a density over a cell is exact for
every continuation that is constant on cells.  In particular, if a landing and
the point representing its cell have the same next state, the grid and continuum
counts are equal, without any assumption excluding zeros inside a cell.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace WideModel

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {W : WideModel H A Ar J S Y} [Fintype Ar]

/-- **Variation data without zero-uniformity.** This is `WideModel.Varies` with
its field `land` removed.  In particular, a density may be zero on only part of
a cell. -/
structure VariesNoZero (W : WideModel H A Ar J S Y) (r : SimpleFunc Y Y)
    (near : S → S → Prop) (ω a s v b t : ℝ) : Prop where
  land_nonneg : 0 ≤ a
  start_nonneg : 0 ≤ s
  vol_nonneg : 0 ≤ v
  act_nonneg : 0 ≤ b
  dur_nonneg : 0 ≤ t
  refl : ∀ x, near x x
  step : ∀ {x' x}, near x' x → ∀ z, near (W.next x' (r z)) (W.next x z)
  rank_eq : ∀ {x' x}, near x' x → W.rank x' = W.rank x
  end_iff : ∀ {x' x}, near x' x → (x' ∈ W.terminal ↔ x ∈ W.terminal)
  start : ∀ {x' x}, near x' x → x ∉ W.terminal → ∀ h o j y,
    Upto s (W.aim h o j x' y) (W.aim h o j x y)
  vol : ∀ {x' x}, near x' x → x ∉ W.terminal → NearVol v (W.vol x') (W.vol x)
  act : ∀ {x' x}, near x' x → x ∉ W.terminal → ∀ c y,
    Upto b (W.robot x' c * W.move c x' y) (W.robot x c * W.move c x y)
  dur_land : ∀ c x y, NearDur ω t (W.dur c x (r y)) (W.dur c x y)
  dur_start : ∀ {x' x}, near x' x → ∀ c y, NearDur ω t (W.dur c x' y) (W.dur c x y)

/-- Every ordinary variation proof gives variation proof without zero-uniformity. omit [Fintype Ar] in
-/
theorem Varies.toVariesNoZero {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t : ℝ}
    (hv : W.Varies r near ω a s v b t) : W.VariesNoZero r near ω a s v b t where
  land_nonneg := hv.land_nonneg
  start_nonneg := hv.start_nonneg
  vol_nonneg := hv.vol_nonneg
  act_nonneg := hv.act_nonneg
  dur_nonneg := hv.dur_nonneg
  refl := hv.refl
  step := hv.step
  rank_eq := hv.rank_eq
  end_iff := hv.end_iff
  start := hv.start
  vol := hv.vol
  act := hv.act
  dur_land := hv.dur_land
  dur_start := hv.dur_start

variable {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t : ℝ}

/-- The remaining variation fields still imply that the grid keeps the rank. omit [Fintype Ar] in
-/
theorem VariesNoZero.keeps (hv : W.VariesNoZero r near ω a s v b t) : W.Keeps r :=
  fun x z => hv.rank_eq (hv.step (hv.refl x) z)

variable [Fintype A] {m : MetricPar}

/-- The density on one cell, before composing with the grid map. -/
noncomputable def cellDens (W : WideModel H A Ar J S Y) (m : MetricPar)
    (r : SimpleFunc Y Y) (h : H) (x : S) (y : Y) : ℝ :=
  ∑ a : Option A, (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
    (W.cellChance r h a x y / (W.vol x).real (r ⁻¹' {y})) ^ m.ζ

/-- `gridDens` is `cellDens` composed with the grid map. omit [Fintype Ar] in
-/
theorem gridDens_eq_cellDens (W : WideModel H A Ar J S Y) (m : MetricPar)
    (r : SimpleFunc Y Y) (h : H) (x : S) (z : Y) :
    W.gridDens m r h x z = W.cellDens m r h x (r z) := rfl

namespace NoZero

/-- With one way to aim, `reach` is just that way's density. omit [Fintype Ar] [Fintype A] in
-/
theorem reach_eq_aim [Unique J] (W : WideModel H A Ar J S Y) (h : H) (a : Option A)
    (x : S) (y : Y) : W.reach h a x y = W.aim h a default x y := by
  rw [reach, ciSup_unique]

/-- With one way to aim, `cellChance` is just that way's integral over the cell. omit [Fintype Ar] [Fintype A] in
-/
theorem cellChance_eq_integral [Unique J] (W : WideModel H A Ar J S Y)
    (r : SimpleFunc Y Y) (h : H) (a : Option A) (x : S) (y : Y) :
    W.cellChance r h a x y = ∫ z in r ⁻¹' {y}, W.aim h a default x z ∂W.vol x := by
  rw [cellChance, ciSup_unique]

/-- At `ζ = 1`, the continuum density is the sum of the one-aim densities. -/
theorem countDens_eq_sum_aim [Unique J] (W : WideModel H A Ar J S Y) {m : MetricPar}
    (hζ : m.ζ = 1) (h : H) (x : S) (y : Y) :
    W.countDens m h x y = ∑ a : Option A, W.aim h a default x y := by
  simp [countDens, reach_eq_aim, hζ]

/-- The function form of `countDens_eq_sum_aim`, convenient under integrals. -/
theorem countDens_eq_sum_aim_fun [Unique J] (W : WideModel H A Ar J S Y) {m : MetricPar}
    (hζ : m.ζ = 1) (h : H) (x : S) :
    W.countDens m h x = fun y => ∑ a : Option A, W.aim h a default x y := by
  funext y
  exact countDens_eq_sum_aim W hζ h x y

/-- At `ζ = 1`, the cell density is the sum of the one-aim mean densities. -/
theorem cellDens_eq_sum_cellChance [Unique J] (W : WideModel H A Ar J S Y) {m : MetricPar}
    (hζ : m.ζ = 1) (r : SimpleFunc Y Y) (h : H) (x : S) (y : Y) :
    W.cellDens m r h x y = ∑ a : Option A,
      W.cellChance r h a x y / (W.vol x).real (r ⁻¹' {y}) := by
  simp [cellDens, hζ]

/-- At `ζ = 1` with one way to aim, the continuum density is integrable. -/
theorem integrable_countDens [Unique J] (hW : W.Fits) {m : MetricPar} (hζ : m.ζ = 1)
    (h : H) (x : S) : Integrable (W.countDens m h x) (W.vol x) := by
  rw [countDens_eq_sum_aim_fun W hζ]
  exact integrable_finsetSum _ fun a _ => hW.aim_int h a default x

/-- Multiplying a one-aim mean density by its cell volume recovers the cell chance,
including when the cell has volume zero. -/
theorem volume_mul_cellChance_div [Unique J] (W : WideModel H A Ar J S Y) (hW : W.Fits)
    (r : SimpleFunc Y Y) (h : H) (a : Option A) (x : S) (y : Y) :
    (W.vol x).real (r ⁻¹' {y}) *
        (W.cellChance r h a x y / (W.vol x).real (r ⁻¹' {y})) =
      W.cellChance r h a x y := by
  letI := hW.vol_fin x
  by_cases hy : (W.vol x).real (r ⁻¹' {y}) = 0
  · have hμ : W.vol x (r ⁻¹' {y}) = 0 :=
      (measureReal_eq_zero_iff (μ := W.vol x) (s := r ⁻¹' {y})).1 hy
    rw [cellChance_eq_integral, setIntegral_measure_zero _ hμ]
    simp [hy]
  · field_simp

/-- At `ζ = 1` with one way to aim, a cell's volume times its grid density is
exactly the continuum density integrated over that cell. -/
theorem volume_mul_cellDens [Unique J] (hW : W.Fits) {m : MetricPar} (hζ : m.ζ = 1)
    (r : SimpleFunc Y Y) (h : H) (x : S) (y : Y) :
    (W.vol x).real (r ⁻¹' {y}) * W.cellDens m r h x y =
      ∫ z in r ⁻¹' {y}, W.countDens m h x z ∂W.vol x := by
  rw [cellDens_eq_sum_cellChance W hζ, countDens_eq_sum_aim_fun W hζ,
    Finset.mul_sum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    simpa only [cellChance_eq_integral] using
      (volume_mul_cellChance_div W hW r h a x y)
  · intro a _
    exact (hW.aim_int h a default x).integrableOn

/-- **The exact cell-mean identity at `ζ = 1`.** No zero-uniformity is needed. -/
theorem integral_gridDens_mul_eq [Unique J] [MeasurableSingletonClass Y]
    (hW : W.Fits) {m : MetricPar} (hζ : m.ζ = 1) (r : SimpleFunc Y Y)
    (h : H) (x : S) (u : Y → ℝ) :
    (∫ z, W.gridDens m r h x z * u (r z) ∂W.vol x) =
      ∫ z, W.countDens m h x z * u (r z) ∂W.vol x := by
  letI := hW.vol_fin x
  rw [show (fun z => W.gridDens m r h x z * u (r z)) =
      (fun z => (fun y => W.cellDens m r h x y * u y) (r z)) from rfl]
  have hleft := sum_grid (vol := W.vol x) r (fun y => W.cellDens m r h x y * u y)
  have hright := sum_grid_mul r (integrable_countDens hW hζ h x) u
  rw [hleft, hright]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, volume_mul_cellDens hW hζ r h x y]

/-- **A positive replacement for `gridV_upto`.** At `ζ = 1`, with one way to
aim and with landings and their cell representatives leading to the same next
state, the grid count equals the continuum count.  The hypothesis `hnext` makes
the continuation constant on cells; no condition on zeros of the density is
used. -/
theorem gridV_eq_wideV [Unique J] [MeasurableSingletonClass Y]
    (hW : W.Fits) {m : MetricPar} (hζ : 0 < m.ζ) (hζ1 : m.ζ = 1)
    (hp : 0 < m.p₀) {r : SimpleFunc Y Y} (hr : W.Keeps r)
    (hnext : ∀ x z, W.next x z = W.next x (r z))
    (Vbar : H → S → ℝ) (h : H) :
    W.gridV m r Vbar h = W.wideV m Vbar h := by
  apply wideV_unique hW hζ Vbar h
  intro x
  by_cases hx : x ∈ W.terminal
  · rw [countStep, if_pos hx, gridV_end W m r Vbar h hx]
  · rw [countStep, if_neg hx, gridV_move hW hζ hp hr Vbar h hx]
    congr 1
    let u : Y → ℝ := fun y => W.gridV m r Vbar h (W.next x y)
    have hu : ∀ z, W.gridV m r Vbar h (W.next x z) = u (r z) := fun z =>
      congrArg (W.gridV m r Vbar h) (hnext x z)
    rw [integral_gridDens_mul_eq hW hζ1 r h x u]
    apply integral_congr_ae
    filter_upwards [] with z
    change W.countDens m h x z * u (r z) =
      W.countDens m h x z * W.gridV m r Vbar h (W.next x z)
    rw [hu z]

/-- The same exact replacement, with the rank condition obtained from the
variation data rather than supplied separately. -/
theorem gridV_eq_wideV_of_variesNoZero [Unique J] [MeasurableSingletonClass Y]
    (hW : W.Fits) {m : MetricPar} (hζ : 0 < m.ζ) (hζ1 : m.ζ = 1)
    (hp : 0 < m.p₀) {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t : ℝ}
    (hv : W.VariesNoZero r near ω a s v b t)
    (hnext : ∀ x z, W.next x z = W.next x (r z))
    (Vbar : H → S → ℝ) (h : H) :
    W.gridV m r Vbar h = W.wideV m Vbar h :=
  gridV_eq_wideV hW hζ hζ1 hp hv.keeps hnext Vbar h

end NoZero

end WideModel

end SafeAgents
