import Trial.Power.WideMoveCountContinuity
import Trial.Power.WideGridNoZero

namespace SafeAgents.WideOpen.MoveLinearity

open MeasureTheory Constrained WideGrid Set Filter

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype A]

/-- At `ζ = 1` with one way to aim, the density is the displayed finite bilinear sum. -/
theorem densAt_eq_sum_sum [Unique J] {m : MetricPar} (hζ : m.ζ = 1)
    (q : Ar → ℝ) (h : H) (x : S) (z : Y) :
    O.densAt m q h x z = ∑ a : Option A, ∑ b : Ar, q b * O.aimIf h a default b x z := by
  rw [densAt, WideModel.NoZero.countDens_eq_sum_aim _ hζ]
  rfl

/-- Additivity of the one-aim density at `ζ = 1`, for arbitrary real law vectors. -/
theorem densAt_add [Unique J] {m : MetricPar} (hζ : m.ζ = 1)
    (q r : Ar → ℝ) (h : H) (x : S) (z : Y) :
    O.densAt m (q + r) h x z = O.densAt m q h x z + O.densAt m r h x z := by
  simp only [densAt_eq_sum_sum (O := O) hζ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Homogeneity of the one-aim density at `ζ = 1`, for arbitrary real law vectors. -/
theorem densAt_smul [Unique J] {m : MetricPar} (hζ : m.ζ = 1)
    (c : ℝ) (q : Ar → ℝ) (h : H) (x : S) (z : Y) :
    O.densAt m (c • q) h x z = c * O.densAt m q h x z := by
  simp only [densAt_eq_sum_sum (O := O) hζ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The integral of a fixed continuation against the one-aim density, as a linear map.
The integrability hypothesis for every real vector is essential: without it, the Bochner
integral's value zero on nonintegrable functions need not respect addition. -/
noncomputable def countIntegralLinear [Unique J] {m : MetricPar} (hζ : m.ζ = 1)
    (h : H) (x : S) (u : Option H × S → ℝ)
    (hint : ∀ q : Ar → ℝ, Integrable
      (fun z => O.densAt m q h x z * u (some h, O.next x z)) (O.vol x)) :
    (Ar → ℝ) →ₗ[ℝ] ℝ where
  toFun q := ∫ z, O.densAt m q h x z * u (some h, O.next x z) ∂O.vol x
  map_add' q r := by
    simp only [densAt_add (O := O) hζ]
    rw [show (fun z => (O.densAt m q h x z + O.densAt m r h x z) *
        u (some h, O.next x z)) = (fun z =>
        O.densAt m q h x z * u (some h, O.next x z) +
          O.densAt m r h x z * u (some h, O.next x z)) by
      funext z
      ring]
    exact integral_add (hint q) (hint r)
  map_smul' c q := by
    simp only [densAt_smul (O := O) hζ]
    rw [show (fun z => c * O.densAt m q h x z * u (some h, O.next x z)) =
        (fun z => c • (O.densAt m q h x z * u (some h, O.next x z))) by
      funext z
      simp only [smul_eq_mul]
      ring]
    rw [integral_smul]
    rfl

/-- At `ζ = 1` with one way to aim, joint integrability for every real law vector makes
the one-step count continuous, with no measurability assumption on its continuation. -/
theorem continuous_countAt_of_linear_integrable [Unique J] {m : MetricPar}
    (hζ : m.ζ = 1) (Vbar : H → S → ℝ) (u : Option H × S → ℝ) (h : H) (x : S)
    (hint : ∀ q : Ar → ℝ, Integrable
      (fun z => O.densAt m q h x z * u (some h, O.next x z)) (O.vol x)) :
    Continuous fun q => O.countAt (O.densAt m) id Vbar q h x u := by
  unfold countAt
  split_ifs with hx
  · exact continuous_const
  · let L := countIntegralLinear (O := O) hζ h x u hint
    change Continuous fun q => 1 + L q
    exact continuous_const.add (LinearMap.continuous_of_finiteDimensional L)

end SafeAgents.WideOpen.MoveLinearity
