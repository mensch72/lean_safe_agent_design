import Trial.Power.WideError
import Trial.Power.WideSteer

/-!
# How near a grid is in the example of the closed track

In `WideSteer.lean` a person drives along a closed track of the length 1, and each landing misses
the point aimed at by an error with the density `g`. Let the logarithm of `g` to base 2 change by at
most `K` per unit of length, and let no point of the track be further than `δ` from the point of its
cell. Then the person's power on the grid differs from the closed formula of `steer_count` by at
most `2Kδ` bits for each move that is left (`steer_error`). `peak K` is such a density: it falls by
`K` bits per unit of length on both sides of the point aimed at (`peak_facts`).

For `K = 10`, so that the density halves with each tenth of the track, and for 100 equal cells with
their centres as points, this is 0.1 bits for each move. *By hand:* the error really grows with the
number of moves. Where the continuum has the peak of the density, the grid has the greatest mean of
the density over a cell, which is about `Kδ/2` bits less. So in a long play the error is about a
quarter of the bound, if `p₀ ≤ 1`.
-/

namespace SafeAgents

open MeasureTheory Rough

variable {g : AddCircle (1 : ℝ) → ℝ} {N : ℕ}

/-- The distance of two numbers of moves, on a finite range.

* `n`: the length of the range

The result is a pseudometric space. -/
noncomputable abbrev finMetric (n : ℕ) : PseudoMetricSpace (Fin n) :=
  (PseudoMetricSpace.induced (Fin.val : Fin n → ℕ) inferInstance).replaceTopology
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
      Fin.val_injective fun _ _ => isOpen_discrete _).isInducing.eq_induced

attribute [local instance] finMetric

/-- In the example only the landing varies within the cells.

* `g`: the density of the error (implicit)
* `N`: the number of moves at the beginning (implicit)
* `h0`: the density is continuous, not negative, and has the integral 1
* `K`, `hK`, `hg`: the logarithm of the density to base 2 changes by at most `K` per unit of length;
  `K` is not negative
* `δ`, `hδ`, `hδ0`: a bound of the distance between a point of the track and the point of its cell
* `ω`: the discount rate (implicit)
* `r`, `hr`: the grid; the point of a cell has the same number of moves left

The result is a bound of how much the data vary. -/
theorem steer_varies (h0 : ∀ y, 0 ≤ g y) {K δ ω : ℝ} (hK : 0 ≤ K)
    (hg : ∀ u v, g u ≤ 2 ^ (K * dist u v) * g v)
    {r : SimpleFunc (AddCircle (1 : ℝ) × Fin (N + 1)) (AddCircle (1 : ℝ) × Fin (N + 1))}
    (hr : ∀ z, (r z).2 = z.2) (hδ : ∀ z, dist (r z).1 z.1 ≤ δ) (hδ0 : 0 ≤ δ) :
    (steer g N).Varies r ((steer g N).Near δ) ω (2 * K * δ) 0 0 0 0 := by
  have h1 : ∀ k k' : Fin (N + 1), 0 ≤ oneLess k k' := fun k k' => by
    unfold oneLess
    split_ifs <;> norm_num
  have h2 : ∀ d : ℝ, NearDur ω (0 * δ) d d := fun d => by
    rw [zero_mul]
    exact ⟨⟨by simp, by simp⟩, by simp⟩
  have h := WideModel.varies_of_dist (W := steer g N) (r := r) (ω := ω) (K := K) (K' := 0)
    (K'' := 0) (k := 0) (T := 0)
    (fun z => by
      rw [Prod.dist_eq, hr, dist_self]
      exact max_le (hδ z) hδ0) hK le_rfl le_rfl le_rfl le_rfl hδ0
    (fun _ z => ⟨by
      show dist (r z) z ≤ δ
      rw [Prod.dist_eq, hr, dist_self]
      exact max_le (hδ z) hδ0, congrArg Fin.val (hr z), by
        show (r z).2 = 0 ↔ z.2 = 0
        rw [hr]⟩)
    (fun _ _ j x y => mul_nonneg (h0 _) (h1 _ _))
    (fun x _ y => by
      show 0 ≤ (1 : ℝ) * (1 * oneLess x.2 y.2)
      rw [one_mul, one_mul]
      exact h1 _ _)
    (fun _ _ j x z z' hz => by
      have hz' : z.2 = z'.2 := Fin.ext hz
      show g (z.1 - j) * oneLess x.2 z.2 ≤ 2 ^ (K * dist z z') * (g (z'.1 - j) * oneLess x.2 z'.2)
      rw [hz', ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((hg _ (z'.1 - j)).trans ?_) (h1 _ _)
      rw [dist_sub_right]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)) (h0 _))
    (fun _ _ j x x' y hx => by
      have hx' : x.2 = x'.2 := Fin.ext hx
      show g (y.1 - j) * oneLess x.2 y.2 ≤ _ * (g (y.1 - j) * oneLess x'.2 y.2)
      rw [hx', zero_mul, Real.rpow_zero, one_mul])
    (fun _ _ _ => nearVol_self (zero_mul _).ge _)
    (fun _ x x' y hx => by
      have hx' : x.2 = x'.2 := Fin.ext hx
      show (1 : ℝ) * (1 * oneLess x.2 y.2) ≤ 2 ^ (0 * dist x x') * (1 * (1 * oneLess x'.2 y.2))
      rw [hx', zero_mul, Real.rpow_zero, one_mul (1 * (1 * _))])
    (fun _ _ _ => h2 _) (fun _ _ _ => h2 _)
  rwa [zero_mul] at h

/-- **How near a grid is on the closed track.**

* `g`: the density of the error (implicit)
* `N`: the number of moves at the beginning (implicit)
* `hc`, `h0`, `h1`: the density is continuous, not negative, and has the integral 1
* `K`, `hK`, `hg`: the logarithm of the density to base 2 changes by at most `K` per unit of length;
  `K` is not negative
* `δ`, `hδ`, `hδ0`: a bound of the distance between a point of the track and the point of its cell
* `r`, `hr`: the grid; the point of a cell has the same number of moves left
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `x`: the point of the track and the number of moves that are left

The result is a bound. -/
theorem steer_error (hc : Continuous g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∫ y, g y = 1) {K δ : ℝ}
    (hK : 0 ≤ K) (hg : ∀ u v, g u ≤ 2 ^ (K * dist u v) * g v)
    {r : SimpleFunc (AddCircle (1 : ℝ) × Fin (N + 1)) (AddCircle (1 : ℝ) × Fin (N + 1))}
    (hr : ∀ z, (r z).2 = z.2) (hδ : ∀ z, dist (r z).1 z.1 ≤ δ) (hδ0 : 0 ≤ δ) {m : MetricPar}
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (x : AddCircle (1 : ℝ) × Fin (N + 1)) :
    |((steer g N).gridHier r).metricI m (WideModel.gridBar fun _ _ => 1) () (WideModel.gridAt x)
      - levelI m.ζ (∑ i ∈ Finset.range (x.2 + 1),
          ((1 / m.p₀) ^ (1 - m.ζ) * (⨆ z, g z) ^ m.ζ) ^ i)| ≤ x.2 * (2 * K * δ) := by
  have hv := steer_varies (N := N) (ω := 0) h0 hK hg hr hδ hδ0
  have h := WideModel.gridI_error (m := m) (Vbar := fun _ _ => 1) (e := 0)
    (steer_ok (N := N) hc h0 h1) hv hζ hp (fun _ => continuous_const) (fun _ _ => le_rfl) le_rfl
      (fun _ _ _ _ _ => upto_self (mul_zero _).ge zero_le_one) () (hv.refl x)
  rw [WideModel.wideI, steer_count hc h0 h1 hζ, zero_div, add_zero, add_zero, zero_add] at h
  exact h

/-- **An error whose density falls by `K` bits per unit of distance.**

* `K`: how many bits the density falls by per unit of distance
* `u`: the point of the track

The result is a real. -/
noncomputable def peak (K : ℝ) (u : AddCircle (1 : ℝ)) : ℝ :=
  2 ^ (-(K * dist u 0)) / ∫ v : AddCircle (1 : ℝ), (2 : ℝ) ^ (-(K * dist v 0))

/-- The density is continuous.

* `K`: how many bits the density falls by per unit of distance

The result is a continuity. -/
theorem continuous_peak_aux (K : ℝ) :
    Continuous fun u : AddCircle (1 : ℝ) => (2 : ℝ) ^ (-(K * dist u 0)) :=
  (Real.continuous_const_rpow two_ne_zero).comp
    ((continuous_const.mul (continuous_id.dist continuous_const)).neg)

/-- The mass by which the density is divided is positive.

* `K`: how many bits the density falls by per unit of distance

The result is an inequality. -/
theorem peak_mass_pos (K : ℝ) : 0 < ∫ v : AddCircle (1 : ℝ), (2 : ℝ) ^ (-(K * dist v 0)) :=
  (continuous_peak_aux K).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ => Real.rpow_nonneg zero_le_two _)
      (x := 0) (Real.rpow_pos_of_pos two_pos _).ne'

/-- The conditions on the density hold.

* `K`: how many bits the density falls by per unit of distance (implicit)
* `hK`: it is not negative

The result is the list of these conditions. -/
theorem peak_facts {K : ℝ} (hK : 0 ≤ K) : Continuous (peak K) ∧ (∀ y, 0 ≤ peak K y) ∧
    ∫ y, peak K y = 1 ∧ ∀ u v, peak K u ≤ 2 ^ (K * dist u v) * peak K v := by
  have hm := peak_mass_pos K
  refine ⟨(continuous_peak_aux K).div_const _, fun y => div_nonneg (Real.rpow_nonneg zero_le_two _)
    hm.le, ?_, fun u v => ?_⟩
  · unfold peak
    rw [integral_div, div_self hm.ne']
  · unfold peak
    rw [← mul_div_assoc, ← Real.rpow_add two_pos]
    refine div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hm.le
    have h := mul_le_mul_of_nonneg_left (dist_triangle_left v 0 u) hK
    linarith

end SafeAgents
