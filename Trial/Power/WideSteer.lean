import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Trial.Power.WideGridLow

/-!
# An example with a continuum of states: steering along a closed track

A person drives along a closed track of the length 1 and has `N` moves. In each move the person
chooses a point of the track and lands near it: the landing misses the point by a random error with
the density `g`. If nobody aims at anything, every point is equally likely.

`steer_ok` shows that the conditions of `WideModel.Ok` hold for every continuous density. So the
theorems on ever finer grids apply. `steer_count` is the count: if `G` is the greatest value of the
density, `k` moves give `V = ∑_{i ≤ k} (p₀^(ζ−1) G^ζ)^i`. Only the peak of the error's density
matters.
-/

namespace SafeAgents

open MeasureTheory

/-- 1 if the number of moves left falls by one, and 0 otherwise.

* `N`: the number of moves at the beginning (implicit)
* `k`: how many moves are left
* `k'`: how many are left after the move

The result is a real. -/
def oneLess {N : ℕ} (k k' : Fin (N + 1)) : ℝ := if (k' : ℕ) + 1 = k then 1 else 0

/-- **Steering along a closed track.**

* `g`: the density of the error
* `N`: the number of moves

The result is a model whose states are a point of the track and the number of moves that are left.
-/
noncomputable def steer (g : AddCircle (1 : ℝ) → ℝ) (N : ℕ) :
    WideModel Unit Empty Unit (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ) × Fin (N + 1)) where
  terminal := {s | s.2 = 0}
  vol := (volume : Measure (AddCircle (1 : ℝ))).prod Measure.count
  actW _ a := a.elim
  humans _ := 1
  aim _ _ j x y := g (y.1 - j) * oneLess x.2 y.2
  move _ x y := 1 * oneLess x.2 y.2
  dur _ _ _ := 1
  robot _ _ := 1
  rank x := x.2

variable {g : AddCircle (1 : ℝ) → ℝ} {N : ℕ}

/-- One state has one move less, unless no move is left.

* `N`: the number of moves at the beginning (implicit)
* `k`: the number of moves that are left (implicit)
* `hk`: a move is left
* `f`: a function of the number of moves after the move

The result is an equality. -/
theorem sum_oneLess {k : Fin (N + 1)} (hk : k ≠ 0) (f : Fin (N + 1) → ℝ) :
    ∑ k', oneLess k k' * f k' = f ⟨k - 1, by omega⟩ := by
  have hk' : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
  rw [Finset.sum_eq_single ⟨(k : ℕ) - 1, by omega⟩]
  · rw [oneLess, ite_eq_left (by show (k : ℕ) - 1 + 1 = k; omega), one_mul]
  · intro k' _ hne
    rw [oneLess, ite_eq_right, zero_mul]
    exact fun h => hne (Fin.ext (by show (k' : ℕ) = k - 1; omega))
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An integral over the states, for a product.

* `N`, `k`, `hk`, `f`: as in `sum_oneLess`
* `g`: as in `steer`
* `φ`: a function of the point of the track

The result is an equality. -/
theorem steer_integral (φ : AddCircle (1 : ℝ) → ℝ) {k : Fin (N + 1)} (hk : k ≠ 0)
    (f : Fin (N + 1) → ℝ) :
    ∫ y, φ y.1 * (oneLess k y.2 * f y.2) ∂(steer g N).vol =
      (∫ y, φ y) * f ⟨k - 1, by omega⟩ := by
  show ∫ y : AddCircle (1 : ℝ) × Fin (N + 1), _ ∂(volume.prod Measure.count) = _
  rw [integral_prod_mul φ fun k' => oneLess k k' * f k', integral_count, sum_oneLess hk]

/-- **The conditions on the data hold** for every continuous density of the error.

* `g`, `N`: as in `steer`
* `hg`, `h0`, `h1`: the density is continuous, not negative, and has the integral 1

The result is the list of conditions. -/
theorem steer_ok (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∫ y, g y = 1) :
    (steer g N).Ok := by
  have hind : Continuous fun p : Fin (N + 1) × Fin (N + 1) => oneLess p.1 p.2 :=
    continuous_of_discreteTopology
  have hpos : ∀ k k' : Fin (N + 1), 0 ≤ oneLess k k' := fun k k' => by
    unfold oneLess
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hrank : ∀ x y : AddCircle (1 : ℝ) × Fin (N + 1),
      (steer g N).rank x ≤ (steer g N).rank y → oneLess x.2 y.2 = 0 := fun x y h => by
    have h' : (x.2 : ℕ) ≤ y.2 := h
    exact ite_eq_right fun e => by omega
  have hclopen : IsClopen (steer g N).terminal :=
    (isClopen_discrete ({0} : Set (Fin (N + 1)))).preimage continuous_snd
  exact
    { vol_fin := by
        show IsFiniteMeasure ((volume : Measure (AddCircle (1 : ℝ))).prod Measure.count)
        infer_instance
      end_meas := hclopen.isClosed.measurableSet
      end_null := by rw [hclopen.frontier_eq, measure_empty]
      actW_pos := fun _ a => a.elim
      humans_pos := fun _ => one_pos
      aim_nonneg := fun _ _ j x y => mul_nonneg (h0 _) (hpos _ _)
      aim_cont := fun _ _ => (hg.comp ((continuous_fst.comp (continuous_snd.comp
        continuous_snd)).sub continuous_fst)).mul (hind.comp
          ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      aim_le := fun _ _ j x hx => by
        have e := steer_integral (g := g) (fun y => g (y - j)) (k := x.2) hx fun _ => 1
        simp only [mul_one] at e
        rw [integral_sub_right_eq_self] at e
        exact (e.trans h1).le
      aim_rank := fun _ _ j x _ y h => by
        show _ * oneLess x.2 y.2 = 0
        rw [hrank x y h, mul_zero]
      move_nonneg := fun _ x y => mul_nonneg zero_le_one (hpos _ _)
      move_cont := fun _ => continuous_const.mul (hind.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
      move_prob := fun _ x hx => by
        have e := steer_integral (g := g) (fun _ => 1) (k := x.2) hx fun _ => 1
        simp only [mul_one] at e
        refine e.trans ?_
        rw [integral_const, smul_eq_mul, mul_one, measureReal_def, AddCircle.measure_univ,
          ENNReal.ofReal_one, ENNReal.toReal_one]
      move_rank := fun _ x _ y h => by
        show _ * oneLess x.2 y.2 = 0
        rw [hrank x y h, mul_zero]
      dur_nonneg := fun _ _ _ => zero_le_one
      dur_cont := fun _ => continuous_const
      robot_nonneg := fun _ _ => zero_le_one
      robot_sum := fun _ => by simp [steer]
      robot_meas := fun _ => measurable_const
      robot_cont := fun _ _ _ => continuousAt_const
      rank_cont := (continuous_of_discreteTopology (f := fun k : Fin (N + 1) =>
        (k : ℕ))).comp continuous_snd }

/-- The greatest chance per volume is the peak of the density if a move is left.

* `g`, `N`: as in `steer`
* `x`, `y`: the state and the landing

The result is an equality. -/
theorem steer_reach (x y : AddCircle (1 : ℝ) × Fin (N + 1)) :
    (steer g N).reach () none x y = (⨆ z, g z) * oneLess x.2 y.2 := by
  show ⨆ j, g (y.1 - j) * oneLess x.2 y.2 = _
  unfold oneLess
  split_ifs
  · simp only [mul_one]
    exact (Equiv.subLeft y.1).iSup_comp (g := g)
  · simp only [mul_zero, Real.iSup_const_zero]

/-- **The count of steering along a closed track** with `k` moves left, if a state where the model
ends counts 1: `∑_{i ≤ k} (p₀^(ζ−1) G^ζ)^i`, where `G` is the peak of the density of the error.

* `g`, `N`, `hg`, `h0`, `h1`: as in `steer_ok`
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive
* `x`: the state

The result is an equality. -/
theorem steer_count (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∫ y, g y = 1) {m : MetricPar}
    (hζ : 0 < m.ζ) (x : AddCircle (1 : ℝ) × Fin (N + 1)) :
    (steer g N).wideV m (fun _ _ => 1) () x =
      ∑ i ∈ Finset.range (x.2 + 1), ((1 / m.p₀) ^ (1 - m.ζ) * (⨆ z, g z) ^ m.ζ) ^ i := by
  classical
  set q : ℝ := (1 / m.p₀) ^ (1 - m.ζ) * (⨆ z, g z) ^ m.ζ with hq
  refine (congrFun (WideModel.wideV_unique (steer_ok hg h0 h1).fits hζ (fun _ _ => 1) ()
    (fun x => ∑ i ∈ Finset.range (x.2 + 1), q ^ i) fun x => ?_) x).symm
  unfold WideModel.countStep
  by_cases hx : x.2 = 0
  · rw [ite_eq_left (show x ∈ (steer g N).terminal from hx), hx]
    simp
  · rw [ite_eq_right (show x ∉ (steer g N).terminal from hx)]
    have hdens : ∀ y, (steer g N).countDens m () x y = q * oneLess x.2 y.2 := fun y => by
      have e : (steer g N).countDens m () x y =
          (1 / m.p₀) ^ (1 - m.ζ) * (steer g N).reach () none x y ^ m.ζ := by
        rw [WideModel.countDens, Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero]
        rfl
      rw [e, steer_reach]
      unfold oneLess
      split_ifs
      · rw [mul_one, mul_one]
      · rw [mul_zero, mul_zero, Real.zero_rpow hζ.ne', mul_zero]
    simp only [hdens, mul_assoc]
    rw [steer_integral (g := g) (fun _ => q) hx fun k' => ∑ i ∈ Finset.range ((k' : ℕ) + 1), q ^ i]
    have hx' : (x.2 : ℕ) ≠ 0 := fun h => hx (Fin.ext h)
    have e1 : ∫ _ : AddCircle (1 : ℝ), q = q := by
      rw [integral_const, smul_eq_mul, measureReal_def, AddCircle.measure_univ,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    rw [e1, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    show _ = q * ∑ i ∈ Finset.range ((x.2 : ℕ) - 1 + 1), q ^ i
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hx'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => pow_succ' q i

end SafeAgents
