import Trial.Power.Axioms.TwoRatesWait

/-!
# Exact value of a delayed release on a mere wait

The sum formula in `TwoRatesWait` is exact. This file makes the increment at each
moment explicit and records the one-stay closed form. In particular, the exact
value is not obtained by multiplying a one-moment value by `waitWeight`: the
loss `V ^ (-θ)` is nonlinear and the baseline count varies from moment to moment.
-/

namespace SafeAgents.TwoRates

open Finset Filter

/-- The lowering of the discounted loss at one moment when its count increases by
`Δ`. The factor `weight` is the discounted length of the stay. -/
noncomputable def waitMomentReleaseValue (weight θ V Δ : ℝ) : ℝ :=
  weight * (V ^ (-θ) - (V + Δ) ^ (-θ))

/-- Raising the terminal count by `δ` raises the count `j` stays earlier by
`a ^ j * δ`. -/
theorem waitCount_add_const (a V0 δ : ℝ) (j : ℕ) :
    waitCount a (V0 + δ) j = waitCount a V0 j + a ^ j * δ := by
  have h := waitCount_sub a V0 (V0 + δ) j
  rw [show V0 + δ - V0 = δ by ring] at h
  linarith

/-- The exact delayed-release value, with the increment `a ^ (t + 1) * δ` at
moment `t + 1` displayed explicitly. -/
theorem waitHier_metricVL_sub_const_sum_add {K : ℕ} (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ) :
    (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
      ∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ (K - (t + 1)) *
          waitMomentReleaseValue (stayExp m.ωr d) (m.η / m.ζ)
            (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1))
            ((expFactor m.ωH d ^ m.ζ) ^ (t + 1) * δ) := by
  rw [waitHier_metricVL_sub_const_sum (K := K) d m hζ hξ hη hp hV0 hδ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [waitCount_add_const]
  unfold waitMomentReleaseValue
  ring

/-- After one stay, the exact delayed-release value is the one-moment value with
increment `a * δ`, where `a = expFactor ωH d ^ ζ`. -/
theorem waitHier_metricVL_sub_const_sum_one (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ) :
    (waitHier 1 d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier 1 d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
      waitMomentReleaseValue (stayExp m.ωr d) (m.η / m.ζ)
        (waitCount (expFactor m.ωH d ^ m.ζ) V0 1)
        ((expFactor m.ωH d ^ m.ζ) * δ) := by
  simpa [Finset.sum_range_succ] using
    (waitHier_metricVL_sub_const_sum_add (K := 1) d m hζ hξ hη hp hV0 hδ)

/-- The one-stay wait weight, including the terminal moment. -/
theorem waitWeight_one (a g : ℝ) : waitWeight a g 1 = a + g := by
  simp [waitWeight, Finset.sum_range_succ]

/-- Removing the terminal moment from the one-stay wait weight leaves `a`. -/
theorem waitWeight_one_sub_terminal (a g : ℝ) :
    waitWeight a g 1 - g ^ 1 = a := by
  rw [waitWeight_one]
  ring

/-- Exact one-moment release values are not homogeneous in the increment:
 at count `2`, with `θ = 1`, increments `1` and `2` give values proportional to
 `1/6` and `1/4`; neither doubling nor tripling the one-increment value gives
 the two-increment value. -/
theorem waitMomentReleaseValue_not_linear {weight : ℝ} (hweight : 0 < weight) :
    waitMomentReleaseValue weight 1 2 2 ≠
        2 * waitMomentReleaseValue weight 1 2 1 ∧
      waitMomentReleaseValue weight 1 2 2 ≠
        3 * waitMomentReleaseValue weight 1 2 1 := by
  have hleft : waitMomentReleaseValue weight 1 2 2 = weight * (1 / 4 : ℝ) := by
    norm_num [waitMomentReleaseValue, Real.rpow_neg_one]
  have hright : waitMomentReleaseValue weight 1 2 1 = weight * (1 / 6 : ℝ) := by
    norm_num [waitMomentReleaseValue, Real.rpow_neg_one]
  rw [hleft, hright]
  constructor <;> apply ne_of_lt <;> nlinarith

/-- Parameters for a one-stay counterexample: `ζ = ξ = η = 1`, `ωH = 0`
(so `a = 1`) and `ωr = log 2` (so `g = 1/2`). -/
noncomputable def assetCounterPar : MetricPar where
  ζ := 1
  ξ := 1
  η := 1
  β := 0
  p₀ := 1
  ωH := 0
  ωr := Real.log 2

/-- The human discount factor in `assetCounterPar`. -/
noncomputable def assetCounterA : ℝ :=
  expFactor assetCounterPar.ωH 1 ^ assetCounterPar.ζ

/-- The robot discount factor in `assetCounterPar`. -/
noncomputable def assetCounterG : ℝ := expFactor assetCounterPar.ωr 1

/-- The discounted stay length in `assetCounterPar`. -/
noncomputable def assetCounterWeight : ℝ := stayExp assetCounterPar.ωr 1

theorem assetCounterA_eq : assetCounterA = 1 := by
  norm_num [assetCounterA, assetCounterPar, expFactor]

theorem assetCounterG_eq : assetCounterG = 1 / 2 := by
  rw [assetCounterG, expFactor]
  change Real.exp (-(Real.log 2 * 1)) = 1 / 2
  rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem assetCounterTheta_eq : assetCounterPar.η / assetCounterPar.ζ = 1 := by
  norm_num [assetCounterPar]

theorem assetCounterWeight_pos : 0 < assetCounterWeight := by
  have hr : 0 < assetCounterPar.ωr := by
    change 0 < Real.log 2
    exact Real.log_pos (by norm_num)
  have hg : expFactor assetCounterPar.ωr 1 < 1 :=
    expFactor_lt_one hr (by norm_num)
  unfold assetCounterWeight stayExp
  exact div_pos (sub_pos.2 hg) hr

/-- The exact value of releasing `2` after one stay in `assetCounterPar`. -/
noncomputable def assetCounterDelayed : ℝ :=
  (waitHier 1 1).metricVL assetCounterPar (fun _ _ => (1 : ℝ)) (fun _ => (0 : ℝ))
      [⟨(), 0⟩] -
    (waitHier 1 1).metricVL assetCounterPar (fun _ _ => (1 : ℝ) + 2)
      (fun _ => (0 : ℝ)) [⟨(), 0⟩]

/-- The value of releasing `1` immediately, at the same initial count. -/
noncomputable def assetCounterImmediate : ℝ :=
  waitMomentReleaseValue assetCounterWeight (assetCounterPar.η / assetCounterPar.ζ)
    (waitCount assetCounterA 1 1) 1

/-- The full one-stay scaling `R ^ K * waitWeight a g K`, with `R = 2`, `K = 1`. -/
noncomputable def assetCounterScale : ℝ :=
  2 ^ (1 : ℕ) * waitWeight assetCounterA assetCounterG 1

/-- The same scaling after removing the terminal `g ^ K` summand. -/
noncomputable def assetCounterTruncatedScale : ℝ :=
  2 ^ (1 : ℕ) * (waitWeight assetCounterA assetCounterG 1 - assetCounterG ^ 1)

theorem assetCounterDelayed_eq_value :
    assetCounterDelayed = waitMomentReleaseValue assetCounterWeight 1 2 2 := by
  unfold assetCounterDelayed
  rw [waitHier_metricVL_sub_const_sum_one 1 assetCounterPar
    (by norm_num [assetCounterPar]) (by norm_num [assetCounterPar])
    (by norm_num [assetCounterPar]) (by norm_num [assetCounterPar])
    (V0 := (1 : ℝ)) (δ := (2 : ℝ)) (Lx := (0 : ℝ)) (by norm_num) (by norm_num)]
  change waitMomentReleaseValue assetCounterWeight
      (assetCounterPar.η / assetCounterPar.ζ)
      (waitCount assetCounterA 1 1) (assetCounterA * 2) = _
  rw [assetCounterTheta_eq, assetCounterA_eq]
  norm_num [waitCount]

theorem assetCounterImmediate_eq_value :
    assetCounterImmediate = waitMomentReleaseValue assetCounterWeight 1 2 1 := by
  unfold assetCounterImmediate
  rw [assetCounterTheta_eq, assetCounterA_eq]
  norm_num [waitCount]

theorem assetCounterScale_eq : assetCounterScale = 3 := by
  unfold assetCounterScale
  rw [waitWeight_one, assetCounterA_eq, assetCounterG_eq]
  norm_num

theorem assetCounterTruncatedScale_eq : assetCounterTruncatedScale = 2 := by
  unfold assetCounterTruncatedScale
  rw [waitWeight_one_sub_terminal, assetCounterA_eq]
  norm_num

/-- In the concrete one-stay model, neither the full `R ^ K * waitWeight`
scaling nor the terminal-corrected scaling gives the exact delayed value. -/
theorem assetCounter_exact_scaling_ne :
    assetCounterDelayed ≠ assetCounterTruncatedScale * assetCounterImmediate ∧
      assetCounterDelayed ≠ assetCounterScale * assetCounterImmediate := by
  rw [assetCounterDelayed_eq_value, assetCounterImmediate_eq_value,
    assetCounterScale_eq, assetCounterTruncatedScale_eq]
  exact waitMomentReleaseValue_not_linear assetCounterWeight_pos

/-- The exact delayed value is not the terminal-corrected scalar multiple. -/
theorem assetCounter_truncated_scaling_ne :
    assetCounterDelayed ≠ assetCounterTruncatedScale * assetCounterImmediate :=
  assetCounter_exact_scaling_ne.1

/-- The exact delayed value is not the full `R ^ K * waitWeight` scalar multiple. -/
theorem assetCounter_full_scaling_ne :
    assetCounterDelayed ≠ assetCounterScale * assetCounterImmediate :=
  assetCounter_exact_scaling_ne.2

end SafeAgents.TwoRates
