import Trial.Power.UncertainLearning
import SafeAgents.Power.RandLow

/-!
# A correlated random wait need not give the mean-discount `TimeRule`

The two branches of `correlatedLaw` have probability one half each:
`(D, L') = (0, 0)` and `(D, L') = (1, 1)`.  The discount rate is one.
Thus the wait and the landing are correlated, although their marginal laws are
both uniform.  The count rule is the actual `WholeLow.lowRuleUnit` rule used in
`WholeLow.lowRand_iff`.
-/

namespace SafeAgents.Uncertain.M8

open Finset
open SafeAgents.WholeLow

/-- The joint law of the wait and the later power in the counterexample. -/
noncomputable def correlatedLaw : Meas ℝ (RandTime × ℝ) :=
  (1 / 2 : ℝ) • Meas.pure ((0 : RandTime), (0 : ℝ)) +
    (1 - 1 / 2 : ℝ) • Meas.pure (RandTime.sure 1, (1 : ℝ))

/-- The displayed finite law is a law of one move. -/
theorem correlatedLaw_isMoveLaw : IsMoveLaw correlatedLaw := by
  refine ⟨isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _)
    ⟨by norm_num, by norm_num⟩, ?_⟩
  intro m _
  exact RandTime.zero_le m.1

/-- The long-term power computed by the count rule on `correlatedLaw`. -/
noncomputable def correlatedL : ℝ :=
  lowRuleUnit 1 1 (RandTime.disc 1) 0 correlatedLaw

/-- The mean discount of the wait marginal. -/
noncomputable def meanDiscount : ℝ :=
  (1 + RandTime.disc 1 (RandTime.sure 1)) / 2

/-- The powerlessness of power one at exponent one. -/
theorem lowOf_one_one_m8 : lowOf 1 1 = 1 / 2 := by
  rw [lowOf, mul_one, Real.rpow_neg_one]
  norm_num

/-- The expectation in the count rule, evaluated on the two branches. -/
theorem correlated_expect :
    Meas.expect correlatedLaw
        (fun m => 1 * (1 - RandTime.disc 1 m.1) * lowOf 1 0 +
          RandTime.disc 1 m.1 * lowOf 1 m.2) =
      1 - RandTime.disc 1 (RandTime.sure 1) / 4 := by
  rw [correlatedLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure, Meas.expect_pure]
  simp only [smul_eq_mul]
  have hzero : RandTime.disc 1 (0 : RandTime) = 1 :=
    (RandTime.isDisc_disc (one_pos : (0 : ℝ) < 1)).zero
  rw [hzero, lowOf_zero, lowOf_one_one_m8]
  ring

/-- The count-derived powerlessness is `1 - q/4`, where `q = E[e^(-D)]` on
the unit wait. -/
theorem lowOf_correlatedL :
    lowOf 1 correlatedL = 1 - RandTime.disc 1 (RandTime.sure 1) / 4 := by
  have hq0 : 0 < RandTime.disc 1 (RandTime.sure 1) :=
    (RandTime.disc_mem (by norm_num) _).1
  have hq1 : RandTime.disc 1 (RandTime.sure 1) < 1 :=
    RandTime.disc_lt_one one_pos (RandTime.sure_pos one_pos)
  rw [correlatedL, lowRuleUnit, correlated_expect,
    lowOf_levelL one_ne_zero (by nlinarith)]

/-- The situation-only discount is exactly the expectation of the wait
discount under the joint law. -/
theorem correlated_meanDiscount :
    Meas.expect correlatedLaw (fun m => RandTime.disc 1 m.1) = meanDiscount := by
  rw [correlatedLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure, Meas.expect_pure]
  simp only [smul_eq_mul]
  have hzero : RandTime.disc 1 (0 : RandTime) = 1 :=
    (RandTime.isDisc_disc (one_pos : (0 : ℝ) < 1)).zero
  rw [hzero]
  unfold meanDiscount
  ring

/-- The oppositely correlated law: the same two waits and the same two
landing values, but paired in the opposite order. -/
noncomputable def oppositeLaw : Meas ℝ (RandTime × ℝ) :=
  (1 / 2 : ℝ) • Meas.pure ((0 : RandTime), (1 : ℝ)) +
    (1 - 1 / 2 : ℝ) • Meas.pure (RandTime.sure 1, (0 : ℝ))

/-- The opposite finite law is also a law of one move. -/
theorem oppositeLaw_isMoveLaw : IsMoveLaw oppositeLaw := by
  refine ⟨isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _)
    ⟨by norm_num, by norm_num⟩, ?_⟩
  intro m _
  exact RandTime.zero_le m.1

/-- The count-derived long-term power for the opposite pairing. -/
noncomputable def oppositeL : ℝ :=
  lowRuleUnit 1 1 (RandTime.disc 1) 0 oppositeLaw

/-- The expectation in the count rule for the opposite pairing. -/
theorem opposite_expect :
    Meas.expect oppositeLaw
        (fun m => 1 * (1 - RandTime.disc 1 m.1) * lowOf 1 0 +
          RandTime.disc 1 m.1 * lowOf 1 m.2) = 3 / 4 := by
  rw [oppositeLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure, Meas.expect_pure]
  simp only [smul_eq_mul]
  have hzero : RandTime.disc 1 (0 : RandTime) = 1 :=
    (RandTime.isDisc_disc (one_pos : (0 : ℝ) < 1)).zero
  rw [hzero, lowOf_zero, lowOf_one_one_m8]
  ring

/-- The opposite count-derived powerlessness is `3/4`. -/
theorem lowOf_oppositeL : lowOf 1 oppositeL = 3 / 4 := by
  rw [oppositeL, lowRuleUnit, opposite_expect,
    lowOf_levelL one_ne_zero (by norm_num)]

/-- The opposite law has the same mean wait discount. -/
theorem opposite_meanDiscount :
    Meas.expect oppositeLaw (fun m => RandTime.disc 1 m.1) = meanDiscount := by
  rw [oppositeLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure, Meas.expect_pure]
  simp only [smul_eq_mul]
  have hzero : RandTime.disc 1 (0 : RandTime) = 1 :=
    (RandTime.isDisc_disc (one_pos : (0 : ℝ) < 1)).zero
  rw [hzero]
  unfold meanDiscount
  ring

/-- The two pairings have the same mean discount. -/
theorem same_meanDiscount :
    Meas.expect correlatedLaw (fun m => RandTime.disc 1 m.1) =
      Meas.expect oppositeLaw (fun m => RandTime.disc 1 m.1) := by
  rw [correlated_meanDiscount, opposite_meanDiscount]

/-- The two pairings also have the same marginal mean landing powerlessness. -/
theorem same_landingLowMean :
    Meas.expect correlatedLaw (fun m => lowOf 1 m.2) =
      Meas.expect oppositeLaw (fun m => lowOf 1 m.2) := by
  rw [correlatedLaw, oppositeLaw, Meas.expect_add, Meas.expect_add,
    Meas.expect_smul, Meas.expect_smul, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure, Meas.expect_pure, Meas.expect_pure, Meas.expect_pure]
  simp only [smul_eq_mul, lowOf_zero, lowOf_one_one_m8]
  ring

/-- Same wait and landing marginals, but different count-derived powers. -/
theorem correlatedL_ne_oppositeL : correlatedL ≠ oppositeL := by
  intro h
  have e := congrArg (lowOf 1) h
  have hq1 : RandTime.disc 1 (RandTime.sure 1) < 1 :=
    RandTime.disc_lt_one one_pos (RandTime.sure_pos one_pos)
  rw [lowOf_correlatedL, lowOf_oppositeL] at e
  nlinarith

/-- Three situations: the current situation `0`, and the two possible
landings `1` and `2`. -/
noncomputable def counterT : Fin 3 → Fin 3 → ℝ := fun s t =>
  if s = 0 then
    if t = 1 then 1 / 2 else if t = 2 then 1 / 2 else 0
  else if t = s then 1 else 0

/-- The marginal transition law at the current situation. -/
theorem counterT_law : IsLaw (counterT 0) := by
  constructor
  · intro i
    unfold counterT
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_three]
    norm_num [counterT]

/-- Every row of the displayed transition kernel is a probability law. -/
theorem counterT_laws : ∀ s, IsLaw (counterT s) := by
  intro s
  constructor
  · intro i
    unfold counterT
    split_ifs <;> norm_num
  · fin_cases s <;> rw [Fin.sum_univ_three] <;> norm_num [counterT]

/-- The common present power and the situation-dependent discount. -/
def counterP : Fin 3 → ℝ := fun _ => 0

noncomputable def counterA : Fin 3 → ℝ := fun _ => meanDiscount

/-- The count-derived value at the current situation and the two landing
values. -/
noncomputable def counterL : Fin 3 → ℝ := fun s =>
  if s = 0 then correlatedL else if s = 1 then 0 else 1

/-- **The mean discount does not give `TimeRule` for this correlated count.**
The transition row is the marginal landing law, and `counterA 0` is exactly
`E[exp (-D)]` by `correlated_meanDiscount`. -/
theorem correlated_meanDiscount_not_timeRule :
    ¬ TimeRule 1 1 counterA counterT counterP counterL := by
  intro h
  have e := h 0
  have hq1 : RandTime.disc 1 (RandTime.sure 1) < 1 :=
    RandTime.disc_lt_one one_pos (RandTime.sure_pos one_pos)
  have hL0 : counterL 0 = correlatedL := by simp [counterL]
  rw [hL0, lowOf_correlatedL] at e
  simp only [counterA, counterP, counterT, counterL, Fin.sum_univ_three] at e
  norm_num [lowOf_zero, lowOf_one_one_m8] at e
  unfold meanDiscount at e
  nlinarith

end SafeAgents.Uncertain.M8
