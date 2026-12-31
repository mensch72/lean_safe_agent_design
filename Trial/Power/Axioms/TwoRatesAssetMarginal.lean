import Trial.Power.Axioms.TwoRatesAssetValue

/-!
# Marginal value of a delayed release on a mere wait

The exact delayed-release value is nonlinear in the size of the release, so it is
not a scalar multiple of its one-moment value (see `TwoRatesAssetValue`).  This
module proves the correct first-order statement.  The derivative at zero release
size is the discounted sum of the moment-wise marginal values, with the human
discount and asset-growth factors supplied by the chain rule.
-/

namespace SafeAgents.TwoRates

open Finset Filter
open scoped Topology

/-- The derivative with respect to the increment of `waitMomentReleaseValue`. -/
noncomputable def waitMomentReleaseSlope (weight θ V : ℝ) : ℝ :=
  weight * θ * V ^ (-θ - 1)

/-- The one-moment release value has derivative `waitMomentReleaseSlope` in its
increment, wherever the augmented count is positive. -/
theorem hasDerivAt_waitMomentReleaseValue (weight θ V Δ : ℝ) (hV : 0 < V + Δ) :
    HasDerivAt (fun δ => waitMomentReleaseValue weight θ V δ)
      (waitMomentReleaseSlope weight θ (V + Δ)) Δ := by
  have h := ((hasDerivAt_id Δ).const_add V).rpow_const (p := -θ) (Or.inl hV.ne')
  have hsub := (hasDerivAt_const Δ (V ^ (-θ))).sub h
  unfold waitMomentReleaseSlope
  convert hsub.const_mul weight using 1 <;> simp [waitMomentReleaseValue] <;> ring

/-- At zero increment, the marginal one-moment release value is evaluated at the
baseline count. -/
theorem hasDerivAt_waitMomentReleaseValue_zero (weight θ V : ℝ) (hV : 0 < V) :
    HasDerivAt (fun δ => waitMomentReleaseValue weight θ V δ)
      (waitMomentReleaseSlope weight θ V) 0 := by
  simpa using hasDerivAt_waitMomentReleaseValue weight θ V 0 (by simpa using hV)

/-- The exact delayed-release sum also holds for a negative increment, provided
both the baseline and augmented terminal counts are at least one.  This two-sided
form is what allows differentiation at zero increment. -/
theorem waitHier_metricVL_sub_const_sum_of_one_le {K : ℕ} (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hVδ : 1 ≤ V0 + δ) :
    (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
      stayExp m.ωr d * ∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ (K - (t + 1)) *
          (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1) ^ (-(m.η / m.ζ)) -
            waitCount (expFactor m.ωH d ^ m.ζ) (V0 + δ) (t + 1) ^
              (-(m.η / m.ζ))) := by
  rcases le_total 0 δ with hδ | hδ
  · exact waitHier_metricVL_sub_const_sum d m hζ hξ hη hp hV0 hδ
  · have h := waitHier_metricVL_sub_const_sum (K := K) d m hζ hξ hη hp
      (V0 := V0 + δ) (δ := -δ) (Lx := Lx) hVδ (neg_nonneg.mpr hδ)
    rw [show V0 + δ + -δ = V0 by ring] at h
    have hsum :
        (∑ t ∈ Finset.range K,
          (expFactor m.ωr d) ^ (K - (t + 1)) *
            (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1) ^ (-(m.η / m.ζ)) -
              waitCount (expFactor m.ωH d ^ m.ζ) (V0 + δ) (t + 1) ^
                (-(m.η / m.ζ)))) =
        -∑ t ∈ Finset.range K,
          (expFactor m.ωr d) ^ (K - (t + 1)) *
            (waitCount (expFactor m.ωH d ^ m.ζ) (V0 + δ) (t + 1) ^ (-(m.η / m.ζ)) -
              waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1) ^
                (-(m.η / m.ζ))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      ring
    rw [hsum]
    linear_combination -h

/-- The lowering of the initial discounted loss caused by adding `ε * R ^ K` to
the terminal count after a `K`-stay wait. -/
noncomputable def waitDelayedReleaseValue (K : ℕ) (d : ℝ) (m : MetricPar)
    (V0 Lx R ε : ℝ) : ℝ :=
  (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
    (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩]

/-- The explicit finite-sum form of `waitDelayedReleaseValue`.  The increment at
moment `t + 1` is `(a ^ (t + 1) * R ^ K) * ε`. -/
noncomputable def waitDelayedReleaseSum (K : ℕ) (d : ℝ) (m : MetricPar)
    (V0 R ε : ℝ) : ℝ :=
  ∑ t ∈ Finset.range K,
    (expFactor m.ωr d) ^ (K - (t + 1)) *
      waitMomentReleaseValue (stayExp m.ωr d) (m.η / m.ζ)
        (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1))
        ((expFactor m.ωH d ^ m.ζ) ^ (t + 1) * R ^ K * ε)

/-- The marginal delayed-release value at zero release size.  The factor `R ^ K`
is outside the sum; inside it, moment `t + 1` contributes its robot discount,
its human discount and its one-moment marginal value. -/
noncomputable def waitDelayedReleaseSlope (K : ℕ) (d : ℝ) (m : MetricPar)
    (V0 R : ℝ) : ℝ :=
  R ^ K * ∑ t ∈ Finset.range K,
    (expFactor m.ωr d) ^ (K - (t + 1)) *
      (expFactor m.ωH d ^ m.ζ) ^ (t + 1) *
      waitMomentReleaseSlope (stayExp m.ωr d) (m.η / m.ζ)
        (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1))

/-- Differentiate the explicit delayed-release sum term by term. -/
theorem hasDerivAt_waitDelayedReleaseSum {K : ℕ} (d : ℝ) (m : MetricPar)
    {V0 R : ℝ} (hV0 : 1 < V0) :
    HasDerivAt (waitDelayedReleaseSum K d m V0 R)
      (waitDelayedReleaseSlope K d m V0 R) 0 := by
  have ha : 0 < expFactor m.ωH d ^ m.ζ :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hsum : HasDerivAt
      (fun ε => ∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ (K - (t + 1)) *
          waitMomentReleaseValue (stayExp m.ωr d) (m.η / m.ζ)
            (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1))
            ((expFactor m.ωH d ^ m.ζ) ^ (t + 1) * R ^ K * ε))
      (∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ (K - (t + 1)) *
          (waitMomentReleaseSlope (stayExp m.ωr d) (m.η / m.ζ)
            (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1)) *
            ((expFactor m.ωH d ^ m.ζ) ^ (t + 1) * R ^ K))) 0 := by
    apply HasDerivAt.fun_sum
    intro t ht
    have hW : 0 < waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1) := by
      have h := one_le_waitCount ha.le hV0.le (t + 1)
      linarith
    have houter := hasDerivAt_waitMomentReleaseValue_zero
      (stayExp m.ωr d) (m.η / m.ζ)
      (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1)) hW
    have hline : HasDerivAt
        (fun ε : ℝ => (expFactor m.ωH d ^ m.ζ) ^ (t + 1) * R ^ K * ε)
        ((expFactor m.ωH d ^ m.ζ) ^ (t + 1) * R ^ K) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul
        ((expFactor m.ωH d ^ m.ζ) ^ (t + 1) * R ^ K)
    have hcomp := HasDerivAt.comp_of_eq (0 : ℝ) houter hline (by simp)
    convert hcomp.const_mul ((expFactor m.ωr d) ^ (K - (t + 1))) using 1 <;>
      simp [Function.comp_def] <;> ring
  refine hsum.congr_deriv ?_
  unfold waitDelayedReleaseSlope
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  ring

/-- Near zero release size, the metric delayed-release value agrees with its
explicit finite sum. -/
theorem waitDelayedReleaseValue_eventuallyEq_sum {K : ℕ} (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    {V0 Lx R : ℝ} (hV0 : 1 < V0) :
    waitDelayedReleaseValue K d m V0 Lx R =ᶠ[𝓝 0]
      waitDelayedReleaseSum K d m V0 R := by
  have hcont : ContinuousAt (fun ε : ℝ => V0 + ε * R ^ K) 0 := by fun_prop
  have hmem : Set.Ioi 1 ∈ 𝓝 (V0 + (0 : ℝ) * R ^ K) := by
    simpa using Ioi_mem_nhds hV0
  filter_upwards [hcont.eventually_mem hmem] with ε hε
  change 1 < V0 + ε * R ^ K at hε
  unfold waitDelayedReleaseValue waitDelayedReleaseSum
  rw [waitHier_metricVL_sub_const_sum_of_one_le (K := K) d m hζ hξ hη hp
    (V0 := V0) (δ := ε * R ^ K) (Lx := Lx) hV0.le hε.le]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [waitCount_add_const]
  unfold waitMomentReleaseValue
  ring

/-- **First-order value of a delayed release.**  At zero release size, the exact
metric value has derivative `waitDelayedReleaseSlope`: the discounted sum of the
moment-wise marginal release values, including the human-discount and asset-
growth chain factors. -/
theorem hasDerivAt_waitDelayedReleaseValue {K : ℕ} (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    {V0 Lx R : ℝ} (hV0 : 1 < V0) :
    HasDerivAt (waitDelayedReleaseValue K d m V0 Lx R)
      (waitDelayedReleaseSlope K d m V0 R) 0 := by
  exact (hasDerivAt_waitDelayedReleaseSum d m hV0).congr_of_eventuallyEq
    (waitDelayedReleaseValue_eventuallyEq_sum d m hζ hξ hη hp hV0)

end SafeAgents.TwoRates
