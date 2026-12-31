import Trial.Power.UncertainRandomCountBridge
import Trial.Power.UncertainLearning

/-!
# Independent random waits through the exponent-one count rule

The count axioms (Sure), (Chance) and (Cap) force count exponent one.  At that
exponent the event and capability rules agree.  This file connects their closed
form to `WholeLow.lowRuleUnit` on the product finite law, under the normalization
`κ * lowOf η P = (1 - expFactor ω 1)⁻¹`.
-/

namespace SafeAgents.Uncertain.IndependentWaitCap

open Set Finset WholeLow RandomCountBridge

/-- Two functions with the same values on the durations occurring in `D` have
the same wait mean. -/
theorem waitMean_congr {f g : ℝ → ℝ} {D : Multiset (ℝ × ℝ)}
    (h : ∀ p ∈ D, f p.2 = g p.2) : waitMean f D = waitMean g D := by
  unfold waitMean
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => by rw [h p hp])

/-- The real power of the one-step exponential discount is the exponential
discount of the duration. -/
theorem expFactor_one_rpow (ω d : ℝ) :
    expFactor ω 1 ^ d = expFactor ω d := by
  unfold expFactor
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- On a finite wait, the mean of the `RandTime` discounts of sure durations is
the mean exponential discount. -/
theorem waitMean_disc_sure (ω : ℝ) {D : Multiset (ℝ × ℝ)} (hD : IsWait D) :
    waitMean (fun d => RandTime.disc ω (RandTime.sure d)) D =
      waitMean (expFactor ω) D := by
  unfold waitMean
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => by
    change p.1 * RandTime.disc ω (RandTime.sure p.2) = p.1 * expFactor ω p.2
    rw [RandTime.disc_sure ω (hD.1 p hp).2])

/-- The count-rule discount `a ^ d`, with `a = expFactor ω 1`, has wait mean
`E[expFactor ω D]`. -/
theorem waitMean_expFactor_one_rpow (ω : ℝ) (D : Multiset (ℝ × ℝ)) :
    waitMean (fun d => expFactor ω 1 ^ d) D = waitMean (expFactor ω) D := by
  apply waitMean_congr
  intro p _
  exact expFactor_one_rpow ω p.2

/-- **Product expectation for the unit long-term-power rule.**  Independence
factors the random wait from the landing value; normalization of the wait law
also evaluates the expectation of the present-power term. -/
theorem expect_independentRandMove_lowRuleUnit (η κ ω P : ℝ)
    (D N : Multiset (ℝ × ℝ)) (hD : IsWait D)
    (hN : Meas.IsProb (pairsLaw N)) :
    Meas.expect (independentRandMove D N)
        (fun m => κ * (1 - RandTime.disc ω m.1) * lowOf η P +
          RandTime.disc ω m.1 * lowOf η m.2) =
      κ * (1 - waitMean (expFactor ω) D) * lowOf η P +
        waitMean (expFactor ω) D * Meas.expect (pairsLaw N) (lowOf η) := by
  rw [expect_independentRandMove]
  calc
    waitMean (fun d => Meas.expect (pairsLaw N) fun x =>
        κ * (1 - RandTime.disc ω (RandTime.sure d)) * lowOf η P +
          RandTime.disc ω (RandTime.sure d) * lowOf η x) D =
        waitMean (fun d => κ * (1 - expFactor ω d) * lowOf η P +
          expFactor ω d * Meas.expect (pairsLaw N) (lowOf η)) D := by
      apply waitMean_congr
      intro p hp
      rw [RandTime.disc_sure ω (hD.1 p hp).2]
      exact expect_const_add hN _ _ _
    _ = waitMean (fun d => κ * lowOf η P +
          (Meas.expect (pairsLaw N) (lowOf η) - κ * lowOf η P) * expFactor ω d) D := by
      apply waitMean_congr
      intro p _
      ring
    _ = _ := by
      rw [waitMean_affine, hD.2]
      ring

/-- The successor counts obtained by taking powerlessness of each landing power. -/
noncomputable def powerlessnessPairs (η : ℝ) (N : Multiset (ℝ × ℝ)) :
    Multiset (ℝ × ℝ) :=
  N.map fun p => (p.1, lowOf η p.2)

/-- The successor sum in the exponent-one event rule is the landing expectation
of powerlessness. -/
theorem sum_powerlessnessPairs (η : ℝ) (N : Multiset (ℝ × ℝ)) :
    ((powerlessnessPairs η N).map fun p => p.1 * p.2).sum =
      Meas.expect (pairsLaw N) (lowOf η) := by
  rw [expect_pairsLaw]
  simp [powerlessnessPairs, Multiset.map_map]

/-- **Powerlessness of the count-derived one-move power.**  Positivity of the
expectation lets `lowOf_levelL` remove the logarithmic level, and independence
then gives the affine mean-discount expression. -/
theorem lowOf_lowRuleUnit_independentRandMove (η κ ω P : ℝ)
    (D N : Multiset (ℝ × ℝ)) (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (hD : IsWait D) (hN : Meas.IsProb (pairsLaw N)) :
    lowOf η (lowRuleUnit η κ (RandTime.disc ω) P (independentRandMove D N)) =
      κ * (1 - waitMean (expFactor ω) D) * lowOf η P +
        waitMean (expFactor ω) D * Meas.expect (pairsLaw N) (lowOf η) := by
  have hmove : IsMoveLaw (independentRandMove D N) :=
    isMoveLaw_independentRandMove hD hN
  have hpos : 0 < Meas.expect (independentRandMove D N)
      (fun m => κ * (1 - RandTime.disc ω m.1) * lowOf η P +
        RandTime.disc ω m.1 * lowOf η m.2) := by
    apply expect_pos_on hmove.prob
    intro m _
    have hd := RandTime.disc_mem hω m.1
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hκ.le (sub_nonneg.2 hd.2)) (lowOf_pos η P).le)
      (mul_pos hd.1 (lowOf_pos η m.2))
  rw [lowRuleUnit, lowOf_levelL hη hpos]
  exact expect_independentRandMove_lowRuleUnit η κ ω P D N hD hN

/-- **The normalized exponent-one count bridge.**  With one-step count discount
`a = expFactor ω 1` and `κ * lowOf η P = (1 - a)⁻¹`, the powerlessness computed
by `lowRuleUnit` on the independent product law is exactly the event rule at
count exponent one. -/
theorem lowOf_lowRuleUnit_independentRandMove_eq_eventRule (η κ ω P : ℝ)
    (D N : Multiset (ℝ × ℝ)) (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 < ω)
    (hD : IsWait D) (hN : Meas.IsProb (pairsLaw N))
    (hP : κ * lowOf η P = (1 - expFactor ω 1)⁻¹) :
    lowOf η (lowRuleUnit η κ (RandTime.disc ω) P (independentRandMove D N)) =
      eventRule (expFactor ω 1) 1 D (powerlessnessPairs η N) := by
  rw [lowOf_lowRuleUnit_independentRandMove η κ ω P D N hη hκ hω.le hD hN,
    eventRule_eq (expFactor ω 1) 1 (powerlessnessPairs η N) hD]
  simp only [one_mul, Real.rpow_one]
  rw [waitMean_expFactor_one_rpow, sum_powerlessnessPairs]
  have himm : κ * (1 - waitMean (expFactor ω) D) * lowOf η P =
      (1 - waitMean (expFactor ω) D) / (1 - expFactor ω 1) := by
    calc
      κ * (1 - waitMean (expFactor ω) D) * lowOf η P =
          (1 - waitMean (expFactor ω) D) * (κ * lowOf η P) := by ring
      _ = (1 - waitMean (expFactor ω) D) * (1 - expFactor ω 1)⁻¹ := by rw [hP]
      _ = (1 - waitMean (expFactor ω) D) / (1 - expFactor ω 1) := by
        rw [div_eq_mul_inv]
  rw [himm]

end SafeAgents.Uncertain.IndependentWaitCap
