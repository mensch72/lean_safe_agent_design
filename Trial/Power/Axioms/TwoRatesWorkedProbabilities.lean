import Trial.Power.Axioms.TwoRatesChoice

/-!
# Exact probabilities for the two worked two-rates choices

The source note records decimal evaluations of these probabilities.  This file proves
closed forms instead.  The only numerical fact needed about the exponential is
`Real.exp_neg_one_lt_half`.
-/

namespace SafeAgents.TwoRates

open SafeAgents.Constrained

/-- A loss greater than two has long-term power below `-1` bit. -/
theorem roundL_lt_neg_one_of_two_lt_loss {g θ : ℝ} {K : ℕ} {V : ℕ → ℝ}
    (hV : 2 < roundLoss g θ K V) : roundL g θ K V < -1 := by
  have hlog : (1 : ℝ) < Real.logb 2 (roundLoss g θ K V) := by
    have h := Real.logb_lt_logb (b := 2) (x := 2) (y := roundLoss g θ K V)
      (by norm_num) (by norm_num) hV
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  rw [roundL]
  linarith

/-- The soft maximum of two levels below `-1`, at sharpness one, is negative. -/
theorem softMax_two_neg_of_lt_neg_one {A : Type} (a b : A) (f : A → ℝ)
    (ha : f a < -1) (hb : f b < -1) : softMax 1 [a, b] f < 0 := by
  have ha' : Real.exp (f a) < 1 / 2 :=
    (Real.exp_lt_exp.mpr ha).trans Real.exp_neg_one_lt_half
  have hb' : Real.exp (f b) < 1 / 2 :=
    (Real.exp_lt_exp.mpr hb).trans Real.exp_neg_one_lt_half
  have hpos : 0 < Real.exp (f a) + Real.exp (f b) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlt : Real.exp (f a) + Real.exp (f b) < 1 := by linarith
  simpa [softMax] using Real.log_neg hpos hlt

/-- Below the critical level, the worked parameter family puts no weight on assistance. -/
theorem workedPar_weight_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    workedPar.weight r = 0 := by
  simp [Par.weight, workedPar, max_eq_left hr]

/-- Below the critical level, the worked parameter family has unit shortfall penalty. -/
theorem workedPar_penalty_eq_one_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    workedPar.penalty r = 1 := by
  have hr1 : r ≤ 1 := hr.trans zero_le_one
  norm_num [Par.penalty, workedPar, max_eq_right hr1]

/-- At a nonpositive soft-maximum reference, the worked family's use probability is the
Boltzmann weight with coefficient two; the common reference-dependent factor cancels. -/
theorem roundSoftPolicy_workedPar_use_of_softMax_nonpos
    (a g θ R x qH qU : ℝ)
    (hr : softMax workedPar.beta (roundChoice a g θ R x qH qU).menu
      (roundChoice a g θ R x qH qU).after ≤ 0) :
    roundSoftPolicy workedPar (roundChoice a g θ R x qH qU) .use =
      Real.exp (2 * roundL g θ 2 (roundTwoV a R x)) /
        (Real.exp (2 * roundL g θ 2 (roundTwoV a R 0)) +
          Real.exp (2 * roundL g θ 2 (roundTwoV a R x))) := by
  let r := softMax workedPar.beta (roundChoice a g θ R x qH qU).menu
    (roundChoice a g θ R x qH qU).after
  have hr' : r ≤ 0 := hr
  have hbeta : 0 < workedPar.beta := by norm_num [workedPar]
  have hh : roundL g θ 2 (roundTwoV a R 0) ≤ r := by
    dsimp [r]
    change (roundChoice a g θ R x qH qU).after .hold ≤ _
    apply le_softMax hbeta
    simp [roundChoice]
  have hu : roundL g θ 2 (roundTwoV a R x) ≤ r := by
    dsimp [r]
    change (roundChoice a g θ R x qH qU).after .use ≤ _
    apply le_softMax hbeta
    simp [roundChoice]
  have hH : workedPar.weight r * workedPar.betaA * qH -
        workedPar.penalty r * max 0 (r - roundL g θ 2 (roundTwoV a R 0)) +
        (1 - workedPar.weight r) * workedPar.betaP * roundL g θ 2 (roundTwoV a R 0) =
      2 * roundL g θ 2 (roundTwoV a R 0) - r := by
    rw [workedPar_weight_eq_zero_of_nonpos hr', workedPar_penalty_eq_one_of_nonpos hr',
      max_eq_right (sub_nonneg.mpr hh)]
    norm_num [workedPar]
    ring
  have hU : workedPar.weight r * workedPar.betaA * qU -
        workedPar.penalty r * max 0 (r - roundL g θ 2 (roundTwoV a R x)) +
        (1 - workedPar.weight r) * workedPar.betaP * roundL g θ 2 (roundTwoV a R x) =
      2 * roundL g θ 2 (roundTwoV a R x) - r := by
    rw [workedPar_weight_eq_zero_of_nonpos hr', workedPar_penalty_eq_one_of_nonpos hr',
      max_eq_right (sub_nonneg.mpr hu)]
    norm_num [workedPar]
    ring
  simp only [roundSoftPolicy]
  change workedPar.law (roundChoice a g θ R x qH qU) r .use = _
  rw [roundChoice_law_use_expanded workedPar hbeta a g θ R x qH qU r, hH, hU]
  simp only [Real.exp_sub]
  rw [← add_div, div_div_div_cancel_right₀ (Real.exp_pos r).ne']

/-- A two-round choice whose two losses exceed two has negative worked soft maximum. -/
theorem workedPar_softMax_roundChoice_neg_of_two_lt_loss
    (a g θ R x qH qU : ℝ)
    (h0 : 2 < roundLoss g θ 2 (roundTwoV a R 0))
    (hx : 2 < roundLoss g θ 2 (roundTwoV a R x)) :
    softMax workedPar.beta (roundChoice a g θ R x qH qU).menu
      (roundChoice a g θ R x qH qU).after < 0 := by
  have h := softMax_two_neg_of_lt_neg_one (A := StockAction) .hold .use
    (roundChoice a g θ R x qH qU).after
    (roundL_lt_neg_one_of_two_lt_loss h0) (roundL_lt_neg_one_of_two_lt_loss hx)
  simpa [workedPar, roundChoice] using h

/-- The soft-maximum reference in the worked ban case is negative. -/
theorem workedBan_softMax_neg :
    softMax workedPar.beta workedBanChoice.menu workedBanChoice.after < 0 := by
  simpa [workedBanChoice] using
    (workedPar_softMax_roundChoice_neg_of_two_lt_loss
      (3 / 4) (3 / 4) 1 1 (1 / 2) 0 0
      (by rw [worked_ban_losses.1]; norm_num)
      (by rw [worked_ban_losses.2]; norm_num))

/-- The soft-maximum reference in the worked no-ban case is negative. -/
theorem workedNoBan_softMax_neg :
    softMax workedPar.beta workedNoBanChoice.menu workedNoBanChoice.after < 0 := by
  simpa [workedNoBanChoice] using
    (workedPar_softMax_roundChoice_neg_of_two_lt_loss
      (1 / 2) (1 / 2) 1 1 (1 / 3) 0 0
      (by rw [worked_noBan_losses.1]; norm_num)
      (by rw [worked_noBan_losses.2]; norm_num))

/-- Exact use probability in the worked ban case, replacing the note's decimal evaluation. -/
theorem worked_ban_use_probability :
    roundSoftPolicy workedPar workedBanChoice .use =
      Real.exp (2 * (-Real.logb 2 (37 / 14))) /
        (Real.exp (2 * (-Real.logb 2 (25 / 12))) +
          Real.exp (2 * (-Real.logb 2 (37 / 14)))) := by
  have hr : softMax workedPar.beta (roundChoice (3 / 4) (3 / 4) 1 1 (1 / 2) 0 0).menu
      (roundChoice (3 / 4) (3 / 4) 1 1 (1 / 2) 0 0).after ≤ 0 := by
    simpa [workedBanChoice] using workedBan_softMax_neg.le
  change roundSoftPolicy workedPar (roundChoice (3 / 4) (3 / 4) 1 1 (1 / 2) 0 0) .use = _
  rw [roundSoftPolicy_workedPar_use_of_softMax_nonpos
    (3 / 4) (3 / 4) 1 1 (1 / 2) 0 0 hr]
  rw [worked_ban_roundL.1, worked_ban_roundL.2]

/-- Exact use probability in the worked no-ban case, replacing the note's decimal evaluation. -/
theorem worked_noBan_use_probability :
    roundSoftPolicy workedPar workedNoBanChoice .use =
      Real.exp (2 * (-Real.logb 2 (9 / 4))) /
        (Real.exp (2 * (-Real.logb 2 (5 / 2))) +
          Real.exp (2 * (-Real.logb 2 (9 / 4)))) := by
  have hr : softMax workedPar.beta (roundChoice (1 / 2) (1 / 2) 1 1 (1 / 3) 0 0).menu
      (roundChoice (1 / 2) (1 / 2) 1 1 (1 / 3) 0 0).after ≤ 0 := by
    simpa [workedNoBanChoice] using workedNoBan_softMax_neg.le
  change roundSoftPolicy workedPar (roundChoice (1 / 2) (1 / 2) 1 1 (1 / 3) 0 0) .use = _
  rw [roundSoftPolicy_workedPar_use_of_softMax_nonpos
    (1 / 2) (1 / 2) 1 1 (1 / 3) 0 0 hr]
  rw [worked_noBan_roundL.1, worked_noBan_roundL.2]

end SafeAgents.TwoRates
