import Trial.Power.WideSteerError

/-!
# An example with two levels, of which the coarser one is a continuum: a drive and a walk

A person drives along a closed track of the length 1. In each trip the person chooses a point of the
track and parks near it, with an error of the density `g`. Then the finer model starts: the person
walks along a second closed track, chooses a point of it and ends near it. How exact the walk is
depends on where the car stands: at the place `z` of the car the error of the walk has the density
`g' z`. While the finer model runs, the place of the car stays as it is. After the walk the person
is back in the car and can start the next trip.

So the state of the coarser model is a point of a continuum, and it persists while the finer model
runs. As one model of its own (`WideModel`) the example has the place of the car and the number of
landings left as its state. A landing is a point of the track of the level that moves.

* `visits_ok`: the conditions of the theorems on ever finer grids hold for all continuous densities.
* `visits_count`: the count. In the car the place of the car does not matter. On foot it does,
  through the peak of the density of the walk's error at this place; and the count of a drive
  contains the mean of these peaks, to the power `ζ`, over all places where one can park.
* `visits_place`: on foot the person has more power at `z` than at `z'` exactly if the peak at `z`
  is higher.
* `visits_error`: how near a grid is. Here the variation with the place of the car counts too, as
  the grid puts the car at the point of a cell and the car stays there during the walk.
-/

namespace SafeAgents

open MeasureTheory WideGrid Rough

/-- **A drive and a walk in turn.** A state is the place of the car and the number of landings left.
If this number is even, the person is in the car; if it is odd, the person is on foot, and the car
stays where it is.

* `g`: the density of the error of the drive
* `g'`: the density of the walk's error for each place of the car
* `N`: the number of trips at the beginning

The result is a model. -/
noncomputable def visits (g : AddCircle (1 : ℝ) → ℝ)
    (g' : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → ℝ) (N : ℕ) :
    WideModel Unit Empty Unit (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ) × Fin (2 * N + 1))
      (AddCircle (1 : ℝ)) where
  terminal := {x | x.2 = 0}
  border := ∅
  next x y := (if Even (x.2 : ℕ) then y else x.1, ⟨x.2 - 1, by omega⟩)
  vol _ := volume
  actW _ a := a.elim
  humans _ := 1
  aim _ _ j x y := if Even (x.2 : ℕ) then g (y - j) else g' x.1 (y - j)
  move _ _ _ := 1
  dur _ _ _ := 1
  robot _ _ := 1
  rank x := x.2

/-- A function that is one of two continuous ones, depending on the number of landings left, is
continuous.

* `X`, `E`, `[TopologicalSpace X]`, `[TopologicalSpace E]`: two spaces
* `n`, `k`, `hk`: a number below `n` that depends continuously on the point
* `a`, `b`, `ha`, `hb`: the two functions; they are continuous

The result is a continuity. -/
theorem continuous_if_even {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {n : ℕ}
    {k : X → Fin n} (hk : Continuous k) {a b : X → E} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => if Even (k x : ℕ) then a x else b x :=
  Continuous.if (fun x hx => by
    have h : frontier {x | Even (k x : ℕ)} = ∅ :=
      ((isClopen_discrete {i : Fin n | Even (i : ℕ)}).preimage hk).frontier_eq
    rw [h] at hx
    exact absurd hx (Set.notMem_empty x)) ha hb

variable {g : AddCircle (1 : ℝ) → ℝ} {g' : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → ℝ} {N : ℕ}

/-- **The conditions on the data hold** for all continuous densities of the two errors.

* `g`, `g'`, `N`: as in `visits`
* `hg`, `h0`, `h1`: the density of the error of the drive is continuous, not negative, and has the
  integral 1
* `hg'`, `h0'`, `h1'`: so is that of the walk, which is continuous in the place of the car, too

The result is the list of conditions. -/
theorem visits_ok (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∫ y, g y = 1)
    (hg' : Continuous fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => g' p.1 p.2)
    (h0' : ∀ z y, 0 ≤ g' z y) (h1' : ∀ z, ∫ y, g' z y = 1) : (visits g g' N).Ok := by
  have hclopen : IsClopen (visits g g' N).terminal :=
    (isClopen_discrete ({0} : Set (Fin (2 * N + 1)))).preimage continuous_snd
  have hnext : Continuous fun p : (AddCircle (1 : ℝ) × Fin (2 * N + 1)) × AddCircle (1 : ℝ) =>
      (visits g g' N).next p.1 p.2 :=
    (continuous_if_even (continuous_snd.comp continuous_fst) continuous_snd
      (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_of_discreteTopology (f := fun k : Fin (2 * N + 1) =>
          (⟨k - 1, by omega⟩ : Fin (2 * N + 1)))).comp (continuous_snd.comp continuous_fst))
  have hrank : ∀ x ∉ (visits g g' N).terminal, ∀ y,
      ¬(visits g g' N).rank x ≤ (visits g g' N).rank ((visits g g' N).next x y) := by
    intro x hx y h
    have h' : (x.2 : ℕ) ≤ x.2 - 1 := h
    exact hx (Fin.ext (by show (x.2 : ℕ) = 0; omega))
  exact
    { lands :=
        { steady := Steady.const volume
          next_meas := fun x => (hnext.comp (continuous_const.prodMk continuous_id)).measurable
          next_cont := fun x => Filter.Eventually.of_forall fun y => hnext.continuousAt
          next_null := fun x => Filter.Eventually.of_forall fun y => Set.notMem_empty _ }
      end_border := hclopen.frontier_eq.subset
      end_meas := hclopen.isClosed.measurableSet
      actW_pos := fun _ a => a.elim
      humans_pos := fun _ => one_pos
      aim_nonneg := fun _ _ j x y => by
        show 0 ≤ if Even (x.2 : ℕ) then g (y - j) else g' x.1 (y - j)
        split_ifs
        · exact h0 _
        · exact h0' _ _
      aim_cont := fun _ _ => continuous_if_even
        (continuous_snd.comp (continuous_fst.comp continuous_snd))
          (hg.comp ((continuous_snd.comp continuous_snd).sub continuous_fst))
            (hg'.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
              ((continuous_snd.comp continuous_snd).sub continuous_fst)))
      aim_le := fun _ _ j x _ => by
        show ∫ y, (if Even (x.2 : ℕ) then g (y - j) else g' x.1 (y - j)) ≤ 1
        split_ifs
        · exact ((integral_sub_right_eq_self g j).trans h1).le
        · exact ((integral_sub_right_eq_self (g' x.1) j).trans (h1' _)).le
      aim_rank := fun _ _ j x hx y h => absurd h (hrank x hx y)
      move_nonneg := fun _ _ _ => zero_le_one
      move_cont := fun _ => continuous_const
      move_prob := fun _ _ _ => by
        show ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) = 1
        rw [integral_const, smul_eq_mul, mul_one, measureReal_def, AddCircle.measure_univ,
          ENNReal.ofReal_one, ENNReal.toReal_one]
      move_rank := fun _ x hx y h => absurd h (hrank x hx y)
      dur_nonneg := fun _ _ _ => zero_le_one
      dur_cont := fun _ => continuous_const
      robot_nonneg := fun _ _ => zero_le_one
      robot_sum := fun _ => by simp [visits]
      robot_meas := fun _ => measurable_const
      robot_cont := fun _ _ _ => continuousAt_const
      rank_lt := ⟨2 * N + 1, fun x => x.2.2⟩ }

/-- What a landing adds to the count per volume: the peak of the density of the error of the level
that moves, to the power `ζ`, times `p₀^(ζ−1)`.

* `g`, `g'`, `N`: as in `visits`
* `m`: the parameters of the metric (implicit)
* `x`: the state
* `y`: the landing

The result is an equality. -/
theorem visits_dens {m : MetricPar} (x : AddCircle (1 : ℝ) × Fin (2 * N + 1))
    (y : AddCircle (1 : ℝ)) : (visits g g' N).countDens m () x y = (1 / m.p₀) ^ (1 - m.ζ) *
      (if Even (x.2 : ℕ) then ⨆ z, g z else ⨆ z, g' x.1 z) ^ m.ζ := by
  have e : (visits g g' N).countDens m () x y =
      (1 / m.p₀) ^ (1 - m.ζ) * (visits g g' N).reach () none x y ^ m.ζ := by
    rw [WideModel.countDens, Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  rw [e]
  congr 2
  show ⨆ j, (if Even (x.2 : ℕ) then g (y - j) else g' x.1 (y - j)) = _
  split_ifs
  · exact (Equiv.subLeft y).iSup_comp (g := g)
  · exact (Equiv.subLeft y).iSup_comp (g := g' x.1)

/-- **The count in the car** with `n` trips left: `C₀ = 1` and `Cₙ₊₁ = 1 + q (1 + A Cₙ)`.

* `q`, `A`: what a drive adds, and the mean of what a walk adds

The result is a real. -/
def carCount (q A : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + q * (1 + A * carCount q A n)

/-- The peak of the density of the walk's error, as it enters the count, depends continuously on the
place of the car.

* `g'`, `hg'`, `h0'`, `h1'`: as in `visits_ok`
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive

The result is a continuity. -/
theorem continuous_peaks (hg' : Continuous fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
    g' p.1 p.2) (h0' : ∀ z y, 0 ≤ g' z y) (h1' : ∀ z, ∫ y, g' z y = 1) {m : MetricPar}
    (hζ : 0 < m.ζ) :
    Continuous fun z => (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y, g' z y) ^ m.ζ := by
  have h1 : ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, AddCircle.measure_univ,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  have h := (WideModel.continuous_countDens (m := m) (visits_ok (N := 1) (g := fun _ => 1)
    continuous_const (fun _ => zero_le_one) h1 hg' h0' h1') hζ ()).comp
      (f := fun z : AddCircle (1 : ℝ) => ((z, (1 : Fin (2 * 1 + 1))), (0 : AddCircle (1 : ℝ))))
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  refine h.congr fun z => ?_
  exact (visits_dens (g := fun _ => 1) (N := 1) (z, 1) 0).trans (by
    rw [ite_eq_right (show ¬Even (((1 : Fin (2 * 1 + 1)) : ℕ)) by decide)])

/-- **The count of a drive and a walk in turn**, if a state where the model ends counts 1. In the
car it is `Cₙ` with `n` trips left, wherever the car stands. On foot it is `1 + p₀^(ζ−1) G'(z)^ζ Cₙ`
with `n` trips left after the walk, where `G'(z)` is the peak of the density of the walk's error at
the place `z` of the car.

* `g`, `g'`, `N`, `hg`, `h0`, `h1`, `hg'`, `h0'`, `h1'`: as in `visits_ok`
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive
* `x`: the state

The result is an equality. -/
theorem visits_count (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∫ y, g y = 1)
    (hg' : Continuous fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => g' p.1 p.2)
    (h0' : ∀ z y, 0 ≤ g' z y) (h1' : ∀ z, ∫ y, g' z y = 1) {m : MetricPar} (hζ : 0 < m.ζ)
    (x : AddCircle (1 : ℝ) × Fin (2 * N + 1)) :
    (visits g g' N).wideV m (fun _ _ => 1) () x =
      if Even (x.2 : ℕ) then carCount ((1 / m.p₀) ^ (1 - m.ζ) * (⨆ z, g z) ^ m.ζ)
        (∫ z, (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y, g' z y) ^ m.ζ) (x.2 / 2)
      else 1 + (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y, g' x.1 y) ^ m.ζ *
        carCount ((1 / m.p₀) ^ (1 - m.ζ) * (⨆ z, g z) ^ m.ζ)
          (∫ z, (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y, g' z y) ^ m.ζ) (x.2 / 2) := by
  classical
  set q : ℝ := (1 / m.p₀) ^ (1 - m.ζ) * (⨆ z, g z) ^ m.ζ with hq
  set A : ℝ := ∫ z, (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y, g' z y) ^ m.ζ with hA
  have hcont := continuous_peaks (m := m) hg' h0' h1' hζ
  have hint : Integrable fun z => (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y, g' z y) ^ m.ζ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hone : ∀ c : ℝ, ∫ _ : AddCircle (1 : ℝ), c = c := fun c => by
    rw [integral_const, smul_eq_mul, measureReal_def, AddCircle.measure_univ,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  refine (congrFun (WideModel.wideV_unique (visits_ok hg h0 h1 hg' h0' h1').fits hζ
    (fun _ _ => 1) () (fun x => if Even (x.2 : ℕ) then carCount q A (x.2 / 2) else
      1 + (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y, g' x.1 y) ^ m.ζ * carCount q A (x.2 / 2))
        fun x => ?_) x).symm
  unfold WideModel.countStep
  by_cases hx : x.2 = 0
  · rw [ite_eq_left (show x ∈ (visits g g' N).terminal from hx), hx]
    simp [carCount]
  · rw [ite_eq_right (show x ∉ (visits g g' N).terminal from hx)]
    have hx' : (x.2 : ℕ) ≠ 0 := fun h => hx (Fin.ext h)
    simp only [visits_dens]
    by_cases he : Even (x.2 : ℕ)
    · obtain ⟨n, hn⟩ : ∃ n, (x.2 : ℕ) = 2 * (n + 1) := by
        obtain ⟨k, hk⟩ := he
        exact ⟨k - 1, by omega⟩
      have hodd : ¬Even ((x.2 : ℕ) - 1) := by
        rw [hn, Nat.not_even_iff_odd]
        exact ⟨n, by omega⟩
      simp only [he, ite_true]
      have e1 : ∀ y, (if Even (((visits g g' N).next x y).2 : ℕ) then
          carCount q A (((visits g g' N).next x y).2 / 2) else 1 + (1 / m.p₀) ^ (1 - m.ζ) *
            (⨆ y', g' ((visits g g' N).next x y).1 y') ^ m.ζ *
              carCount q A (((visits g g' N).next x y).2 / 2)) =
          1 + (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y', g' y y') ^ m.ζ * carCount q A n := fun y => by
        show (if Even ((x.2 : ℕ) - 1) then _ else 1 + (1 / m.p₀) ^ (1 - m.ζ) *
          (⨆ y', g' (if Even (x.2 : ℕ) then y else x.1) y') ^ m.ζ *
            carCount q A (((x.2 : ℕ) - 1) / 2)) = _
        rw [ite_eq_right hodd, ite_eq_left he, show ((x.2 : ℕ) - 1) / 2 = n by omega]
      simp only [e1]
      have e2 : ∫ y : AddCircle (1 : ℝ), (1 + (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y', g' y y') ^ m.ζ *
          carCount q A n) = 1 + A * carCount q A n := by
        rw [integral_add (integrable_const _) (hint.mul_const _), integral_mul_const, hone]
      rw [integral_const_mul, show (x.2 : ℕ) / 2 = n + 1 by omega]
      exact congrArg (fun t => 1 + q * t) e2.symm
    · have heven : Even ((x.2 : ℕ) - 1) := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
        exact ⟨k, by omega⟩
      have hdiv : ((x.2 : ℕ) - 1) / 2 = x.2 / 2 := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
        omega
      simp only [he, ite_false]
      have e1 : ∀ y, (if Even (((visits g g' N).next x y).2 : ℕ) then
          carCount q A (((visits g g' N).next x y).2 / 2) else 1 + (1 / m.p₀) ^ (1 - m.ζ) *
            (⨆ y', g' ((visits g g' N).next x y).1 y') ^ m.ζ *
              carCount q A (((visits g g' N).next x y).2 / 2)) = carCount q A (x.2 / 2) :=
        fun y => by
          show (if Even ((x.2 : ℕ) - 1) then carCount q A (((x.2 : ℕ) - 1) / 2) else _) = _
          rw [ite_eq_left heven, hdiv]
      simp only [e1]
      exact congrArg (1 + ·) (hone _).symm

/-- The counts in the car are positive.

* `q`, `A`: what a drive adds, and the mean of what a walk adds (implicit)
* `hq`, `hA`: both are not negative
* `n`: the number of trips that are left

The result is an inequality. -/
theorem carCount_pos {q A : ℝ} (hq : 0 ≤ q) (hA : 0 ≤ A) : ∀ n, 0 < carCount q A n
  | 0 => one_pos
  | n + 1 => add_pos_of_pos_of_nonneg one_pos (mul_nonneg hq
      (add_nonneg zero_le_one (mul_nonneg hA (carCount_pos hq hA n).le)))

/-- **What the place of the car is worth.** On foot the person has more power if the car stands at
`z` than if it stands at `z'` exactly if the density of the walk's error has a higher peak at `z`.

* `g`, `g'`, `N`: as in `visits`
* `hg`, `h0`, `h1`: the density of the error of the drive is continuous, not negative, and has the
  integral 1
* `hg'`, `h0'`, `h1'`: so is that of the walk, which is continuous in the place of the car, too
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `k`, `hk`: the number of landings that are left; it is odd, so the person is on foot
* `z`, `z'`: two places of the car

The result is an equivalence. -/
theorem visits_place (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∫ y, g y = 1)
    (hg' : Continuous fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => g' p.1 p.2)
    (h0' : ∀ z y, 0 ≤ g' z y) (h1' : ∀ z, ∫ y, g' z y = 1) {m : MetricPar} (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) {k : Fin (2 * N + 1)} (hk : ¬Even (k : ℕ)) (z z' : AddCircle (1 : ℝ)) :
    (visits g g' N).wideI m (fun _ _ => 1) () (z', k) <
      (visits g g' N).wideI m (fun _ _ => 1) () (z, k) ↔ ⨆ y, g' z' y < ⨆ y, g' z y := by
  have hc : 0 < (1 / m.p₀) ^ (1 - m.ζ) := Real.rpow_pos_of_pos (one_div_pos.2 hp) _
  have hG : ∀ z, 0 ≤ ⨆ y, g' z y := fun z => Real.iSup_nonneg (h0' z)
  have hC := carCount_pos (q := (1 / m.p₀) ^ (1 - m.ζ) * (⨆ z, g z) ^ m.ζ)
    (A := ∫ z, (1 / m.p₀) ^ (1 - m.ζ) * (⨆ y, g' z y) ^ m.ζ)
    (mul_nonneg hc.le (Real.rpow_nonneg (Real.iSup_nonneg h0) _))
    (integral_nonneg fun z => mul_nonneg hc.le (Real.rpow_nonneg (hG z) _)) (k / 2)
  have hV := fun z => WideModel.one_le_wideV (m := m) (visits_ok (N := N) hg h0 h1 hg' h0' h1').fits
    hζ hp (Vbar := fun _ _ => 1) (fun _ _ => le_rfl) () (z, k)
  rw [WideModel.wideI, WideModel.wideI, levelI, levelI,
    mul_lt_mul_iff_right₀ (one_div_pos.2 hζ), Real.logb_lt_logb_iff one_lt_two
      (one_pos.trans_le (hV z')) (one_pos.trans_le (hV z)), visits_count hg h0 h1 hg' h0' h1' hζ,
    visits_count hg h0 h1 hg' h0' h1' hζ, ite_eq_right hk, ite_eq_right hk, add_lt_add_iff_left,
    mul_lt_mul_iff_left₀ hC, mul_lt_mul_iff_right₀ hc,
    Real.rpow_lt_rpow_iff (hG z') (hG z) hζ]

attribute [local instance] finMetric

/-- **How near a grid is.** Let the logarithms to base 2 of both densities change by at most `K` per
unit of length with the landing, and that of the walk by at most `K'` with the place of the car. If
no point is further than `δ` from the point of its cell, the person's power on the grid is off by at
most `(2K + K') δ` bits for each landing that is left.

* `g`, `g'`, `N`: as in `visits`
* `hg`, `h0`, `h1`: the density of the error of the drive is continuous, not negative, and has the
  integral 1
* `hg'`, `h0'`, `h1'`: so is that of the walk, which is continuous in the place of the car, too
* `K`, `K'`, `hK`, `hK'`: how much the logarithms change per unit of length; both are not negative
* `δ`, `hδ`, `hδ0`: a bound of the distance between a point of the track and the point of its cell
* `hl`, `hl'`: the logarithms of both densities change by at most `K` with the landing
* `hs`: that of the walk's changes by at most `K'` with the place of the car
* `r`: the grid (implicit)
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `x`: the state

The result is a bound. -/
theorem visits_error (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∫ y, g y = 1)
    (hg' : Continuous fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => g' p.1 p.2)
    (h0' : ∀ z y, 0 ≤ g' z y) (h1' : ∀ z, ∫ y, g' z y = 1) {K K' δ : ℝ} (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (hl : ∀ u v, g u ≤ 2 ^ (K * dist u v) * g v)
    (hl' : ∀ z u v, g' z u ≤ 2 ^ (K * dist u v) * g' z v)
    (hs : ∀ z z' y, g' z y ≤ 2 ^ (K' * dist z z') * g' z' y)
    {r : SimpleFunc (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))} (hδ : ∀ z, dist (r z) z ≤ δ)
    (hδ0 : 0 ≤ δ) {m : MetricPar} (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (x : AddCircle (1 : ℝ) × Fin (2 * N + 1)) :
    |((visits g g' N).gridHier r).metricI m (WideModel.gridBar fun _ _ => 1) () (WideModel.gridAt x)
      - (visits g g' N).wideI m (fun _ _ => 1) () x| ≤ x.2 * ((2 * K + K') * δ) := by
  have h2 : ∀ d : ℝ, NearDur 0 (0 * δ) d d := fun d => by
    rw [zero_mul]
    exact ⟨⟨by simp, by simp⟩, by simp⟩
  have hsnd : ∀ {x' x : AddCircle (1 : ℝ) × Fin (2 * N + 1)},
      (visits g g' N).rank x' = (visits g g' N).rank x → x'.2 = x.2 := fun h => Fin.ext h
  have hv := WideModel.varies_of_dist (W := visits g g' N) (r := r) (ω := 0) (K := K) (K' := K')
    (K'' := 0) (k := 0) (T := 0) hδ hK hK' le_rfl le_rfl le_rfl hδ0
    (fun {x' x} hn z => by
      obtain ⟨u', k'⟩ := x'
      obtain ⟨u, k⟩ := x
      obtain rfl : k' = k := hsnd hn.2.1
      have hd : dist u' u ≤ δ := (le_max_left _ _).trans hn.1
      refine ⟨?_, rfl, Iff.rfl⟩
      show dist (if Even (k' : ℕ) then r z else u', (⟨k' - 1, by omega⟩ : Fin (2 * N + 1)))
        (if Even (k' : ℕ) then z else u, (⟨k' - 1, by omega⟩ : Fin (2 * N + 1))) ≤ δ
      rw [Prod.dist_eq, dist_self]
      refine max_le ?_ hδ0
      show dist (if Even (k' : ℕ) then r z else u') (if Even (k' : ℕ) then z else u) ≤ δ
      split_ifs
      · exact hδ z
      · exact hd)
    (fun _ _ j x y => by
      show 0 ≤ if Even (x.2 : ℕ) then g (y - j) else g' x.1 (y - j)
      split_ifs
      · exact h0 _
      · exact h0' _ _)
    (fun _ _ _ => mul_nonneg zero_le_one zero_le_one)
    (fun _ _ j x z z' _ => by
      show (if Even (x.2 : ℕ) then g (z - j) else g' x.1 (z - j)) ≤ 2 ^ (K * dist z z') *
        if Even (x.2 : ℕ) then g (z' - j) else g' x.1 (z' - j)
      rw [← dist_sub_right z z' j]
      split_ifs
      · exact hl _ _
      · exact hl' _ _ _)
    (fun _ _ j x x' y hx => by
      show (if Even (x.2 : ℕ) then g (y - j) else g' x.1 (y - j)) ≤ 2 ^ (K' * dist x x') *
        if Even (x'.2 : ℕ) then g (y - j) else g' x'.1 (y - j)
      rw [hsnd hx]
      split_ifs
      · exact le_mul_of_one_le_left (h0 _)
          (Real.one_le_rpow one_le_two (mul_nonneg hK' dist_nonneg))
      · exact (hs x.1 x'.1 _).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
          one_le_two (mul_le_mul_of_nonneg_left (le_max_left _ _) hK')) (h0' _ _)))
    (fun _ _ _ => nearVol_self (zero_mul _).ge _)
    (fun _ x x' y _ => by
      show (1 : ℝ) * 1 ≤ 2 ^ (0 * dist x x') * (1 * 1)
      rw [zero_mul, Real.rpow_zero, one_mul (1 * 1)])
    (fun _ _ _ => h2 _) (fun _ _ _ => h2 _)
  have h := WideModel.gridI_error (m := m) (Vbar := fun _ _ => 1) (e := 0)
    (visits_ok (N := N) hg h0 h1 hg' h0' h1') hv hζ hp (fun _ => continuous_const)
      (fun _ _ => le_rfl) le_rfl (fun _ _ _ _ _ => upto_self (mul_zero _).ge zero_le_one) ()
        (hv.refl x)
  rw [zero_mul, zero_div, add_zero, zero_add, ← add_mul] at h
  exact h

end SafeAgents
