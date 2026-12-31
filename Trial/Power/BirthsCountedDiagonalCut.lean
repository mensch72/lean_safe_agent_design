import Trial.Power.BirthsCountedDivisorClassification

/-!
# A diagonal divisor separating common order from the own-values cut

Changing only the diagonal entry `n now now` to `exp 1 - 1` leaves every
off-diagonal entry equal to one.  Consequently `SameOrder` is unchanged.  Two
explicit one-human profiles nevertheless satisfy the premises of `CutOwn` at
`before` and have different values there.
-/

namespace SafeAgents.CountedTime.DiagonalCutCounterexample

open WholeLow Births Relation
open SafeAgents.CountedTime.DivisorClassification

/-- The unit divisor except at the single diagonal entry `now, now`. -/
noncomputable def nowDiagonalDivisor : Four → Four → ℝ
  | .now, .now => Real.exp 1 - 1
  | _, _ => 1

/-- The first profile has powerlessness `2` at `now` and `1` elsewhere. -/
noncomputable def diagonalCutPower : Unit → Four → ℝ
  | _, .now => -1
  | _, _ => 0

/-- The second profile has powerlessness `1` at `before` and `now`, and `2` at
both future situations. -/
noncomputable def diagonalCutPower' : Unit → Four → ℝ
  | _, .left => -1
  | _, .right => -1
  | _, _ => 0

/-- The strict inequality `2 < exp 1` used in all the numerical calculations. -/
theorem exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  simpa only [one_add_one_eq_two] using
    (Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero)

/-- The changed diagonal entry is nonzero. -/
theorem exp_one_sub_one_ne_zero : Real.exp 1 - 1 ≠ 0 := by
  intro h
  have he : Real.exp 1 = 1 := sub_eq_zero.mp h
  linarith [exp_one_gt_two]

/-- The same nonzero fact in the form produced by `ring_nf`. -/
theorem neg_one_add_exp_one_ne_zero : -1 + Real.exp 1 ≠ 0 := by
  intro h
  apply exp_one_sub_one_ne_zero
  linarith

/-- The square of `exp (-1)` is `exp (-2)`. -/
theorem inv_exp_one_sq : ((Real.exp 1)⁻¹) ^ 2 = (Real.exp 2)⁻¹ := by
  have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  rw [h2, mul_inv, ← pow_two]

theorem nowDiagonalDivisor_pos (s u : Four) : 0 < nowDiagonalDivisor s u := by
  cases s <;> cases u <;> norm_num [nowDiagonalDivisor]

/-- Every entry visible to `SameOrder` is the corresponding unit-divisor entry. -/
theorem offDiagonal_unit_nowDiagonalDivisor :
    OffDiagonalEq (fun _ _ : Four => (1 : ℝ)) nowDiagonalDivisor := by
  intro s u hsu
  cases s <;> cases u <;> simp_all [nowDiagonalDivisor]

/-- The diagonal modification preserves common order for every positive
evaluation-independent weight function. -/
theorem sameOrder_nowDiagonalDivisor_evalIndependent
    {H : Type} [Fintype H] [Nonempty H]
    (w : Four → H → Four → ℝ)
    (hwpos : ∀ s h u, 0 < w s h u) (hw : EvalIndependent w) :
    SameOrder onePar w nowDiagonalDivisor := by
  have hbase : CutOwn onePar w (fun _ _ => (1 : ℝ)) ∧
      SameOrder onePar w (fun _ _ => (1 : ℝ)) := by
    apply cutOwn_and_sameOrder_of_normalized onePar w (fun _ _ => (1 : ℝ))
    · exact hwpos
    · intros
      norm_num
    · intro s s' u h
      simp only [normalized, div_one]
      exact hw s s' u h
  exact sameOrder_of_offDiagonalEq onePar w (fun _ _ => (1 : ℝ)) nowDiagonalDivisor
    offDiagonal_unit_nowDiagonalDivisor hbase.2

/-- At `now`, both profiles have long-term lack `3 / exp 1`; this is the own-value
premise needed at the only successor of `before`. -/
theorem lowAt_now_diagonalCutPower :
    lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower .now =
      3 / Real.exp 1 := by
  simp only [lowAt, lowFrom]
  rw [fork_now]
  norm_num [present, countedSum, unitWeight, nowDiagonalDivisor, diagonalCutPower,
    onePar, lowOf, expFactor, Real.exp_neg]
  field_simp [exp_one_sub_one_ne_zero, neg_one_add_exp_one_ne_zero,
    ne_of_gt (Real.exp_pos 1)]
  ring

/-- The second profile has the same value `3 / exp 1` at `now`. -/
theorem lowAt_now_diagonalCutPower' :
    lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower' .now =
      3 / Real.exp 1 := by
  simp only [lowAt, lowFrom]
  rw [fork_now]
  norm_num [present, countedSum, unitWeight, nowDiagonalDivisor, diagonalCutPower',
    onePar, lowOf, expFactor, Real.exp_neg]
  field_simp [exp_one_sub_one_ne_zero, neg_one_add_exp_one_ne_zero,
    ne_of_gt (Real.exp_pos 1)]
  ring

/-- The first profile's value at `before`, evaluated from `before`. -/
theorem lowAt_before_diagonalCutPower :
    lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower .before =
      1 + (Real.exp 1)⁻¹ - ((Real.exp 1)⁻¹) ^ 2 := by
  simp only [lowAt, lowFrom]
  rw [fork_before_longLow, fork_now]
  norm_num [present, countedSum, unitWeight, nowDiagonalDivisor, diagonalCutPower,
    onePar, lowOf, expFactor, Real.exp_neg]
  rw [← inv_exp_one_sq]
  ring

/-- The second profile's value at `before`, evaluated from `before`. -/
theorem lowAt_before_diagonalCutPower' :
    lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower' .before =
      1 + ((Real.exp 1)⁻¹) ^ 2 := by
  simp only [lowAt, lowFrom]
  rw [fork_before_longLow, fork_now]
  norm_num [present, countedSum, unitWeight, nowDiagonalDivisor, diagonalCutPower',
    onePar, lowOf, expFactor, Real.exp_neg]
  rw [← inv_exp_one_sq]
  ring

/-- The exact gap between the two values at `before`. -/
theorem lowAt_before_diagonalCutPower_sub :
    lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower .before -
      lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower' .before =
        (Real.exp 1 - 2) / (Real.exp 1) ^ 2 := by
  rw [lowAt_before_diagonalCutPower, lowAt_before_diagonalCutPower']
  field_simp [ne_of_gt (Real.exp_pos 1)]
  ring

/-- **A positive diagonal-only divisor can preserve `SameOrder` and refute
`CutOwn`.**  At `before` the counted sums agree, the only successor is `now`,
and the own values there agree by the two `3 / exp 1` calculations.  The
conclusion fails because the exact gap is `(exp 1 - 2) / (exp 1)^2 > 0`. -/
theorem not_cutOwn_nowDiagonalDivisor :
    ¬ CutOwn onePar unitWeight nowDiagonalDivisor := by
  intro hcut
  have hcount :
      countedSum onePar.ξ unitWeight nowDiagonalDivisor diagonalCutPower .before .before =
        countedSum onePar.ξ unitWeight nowDiagonalDivisor diagonalCutPower' .before .before := by
    norm_num [countedSum, unitWeight, nowDiagonalDivisor, diagonalCutPower,
      diagonalCutPower', onePar, lowOf]
  have hown :
      lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower .now =
        lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower' .now := by
    rw [lowAt_now_diagonalCutPower, lowAt_now_diagonalCutPower']
  have hnext : ∀ u, fork.Moves .before u →
      lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower u =
        lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower' u := by
    intro u hu
    rw [eq_now_of_fork_before_moves hu]
    exact hown
  have hconcl := hcut fork diagonalCutPower diagonalCutPower' .before
    fork_not_edge.1 hcount hnext
  have hpos : 0 <
      lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower .before -
        lowAt fork onePar unitWeight nowDiagonalDivisor diagonalCutPower' .before := by
    rw [lowAt_before_diagonalCutPower_sub]
    exact div_pos (sub_pos.mpr exp_one_gt_two) (sq_pos_of_pos (Real.exp_pos 1))
  exact (sub_ne_zero.mp (ne_of_gt hpos)) hconcl

/-- The finite counterexample separates the two over-time axioms in the
direction `SameOrder` without `CutOwn`. -/
theorem sameOrder_but_not_cutOwn_nowDiagonalDivisor :
    SameOrder onePar unitWeight nowDiagonalDivisor ∧
      ¬ CutOwn onePar unitWeight nowDiagonalDivisor := by
  refine ⟨?_, not_cutOwn_nowDiagonalDivisor⟩
  exact sameOrder_nowDiagonalDivisor_evalIndependent unitWeight
    unitWeight_pos_and_evalIndependent.1 unitWeight_pos_and_evalIndependent.2

end SafeAgents.CountedTime.DiagonalCutCounterexample
